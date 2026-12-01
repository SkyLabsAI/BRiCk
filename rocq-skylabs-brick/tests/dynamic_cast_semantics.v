(*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)
Require Import skylabs.iris.extra.proofmode.proofmode.
Require Import skylabs.lang.cpp.cpp.
Require Import skylabs.lang.cpp.logic.dispatch.
Require Import skylabs.lang.cpp.parser.plugin.cpp2v.

(** * Semantics of <<dynamic_cast>>

    [dyncast_in] on a small hierarchy, and the rules used by hand. *)

cpp.prog source prog cpp:{{
  struct A { virtual ~A() {} };
  struct B : A {};
  struct C : A {};
  struct X { virtual ~X() {} };
  struct D : B, C, X {};     // two [A] subobjects
  struct P : private X, B {};
  struct Q : protected B {};

  D* down(B* b) { return dynamic_cast<D*>(b); }
  const void* to_void(B* b) { return dynamic_cast<const void*>(b); }
}}.

Section dyncast.
  Context {σ : genv}.
  #[local] Notation dc mdc target := (dyncast_in source mdc%cpp_name target%cpp_name).

  (** Downcasts ([expr.dynamic.cast]/9.1). *)
  Example down_D : dc ["D"; "B"] "D" = Some (Some (DcOffset (base_to_derived "D" ["B"]%cpp_name))).
  Proof. by vm_compute. Qed.
  Example down_B : dc ["D"; "B"; "A"] "B" = Some (Some (DcOffset (base_to_derived "B" ["A"]%cpp_name))).
  Proof. by vm_compute. Qed.
  (** The static type itself. *)
  Example down_self : dc ["D"; "B"] "B" = Some (Some (DcOffset (base_to_derived "B" []%cpp_name))).
  Proof. by vm_compute. Qed.

  (** Crosscasts ([expr.dynamic.cast]/9.2). *)
  Example cross_X : dc ["D"; "B"] "X" =
    Some (Some (DcOffset (base_to_derived "D" ["B"]%cpp_name ,, derived_to_base "D" ["X"]%cpp_name))).
  Proof. by vm_compute. Qed.
  Example cross_C : dc ["D"; "X"] "C" =
    Some (Some (DcOffset (base_to_derived "D" ["X"]%cpp_name ,, derived_to_base "D" ["C"]%cpp_name))).
  Proof. by vm_compute. Qed.

  (** Ambiguous base: [D] has two [A] subobjects. *)
  Example ambiguous : dc ["D"; "X"] "A" = Some None.
  Proof. by vm_compute. Qed.

  (** Non-public bases. *)
  Example private_target : dc ["P"; "B"] "X" = Some None.
  Proof. by vm_compute. Qed.
  Example private_operand : dc ["P"; "X"] "B" = Some None.
  Proof. by vm_compute. Qed.
  Example protected_down : dc ["Q"; "B"] "Q" = Some None.
  Proof. by vm_compute. Qed.

  (** No object, or unknown classes. *)
  Example no_mdc : dc [] "D" = None.
  Proof. by vm_compute. Qed.
  Example unknown : dc ["Z"; "B"] "D" = None.
  Proof. by vm_compute. Qed.
End dyncast.

(** ** The rules, by hand *)
Section rules.
  Context `{Σ : cpp_logic} {σ : genv} (MOD : source ⊧ σ).
  Context (tu : translation_unit) (ρ : region).
  #[local] Set Default Proof Using "MOD".

  Lemma dyncast_down_D : dyncast ["D"; "B"]%cpp_name "D"%cpp_name =
    Some (Some (DcOffset (base_to_derived "D" ["B"]%cpp_name))).
  Proof. apply: (tu_dyncast_ok source MOD). by vm_compute. Qed.

  (** <<dynamic_cast<D*>(b)>> for a [b] of the [B] subobject of a [D]. *)
  Lemma wp_dynamic_cast_down e (p : ptr) q Q :
    type_of e = Tptr (Tnamed "B") -> p <> nullptr ->
    wp_operand tu ρ e (fun v free =>
      [| v = Vptr p |] ** p |-> derivationR "B" ["D"; "B"]%cpp_name q **
      (p |-> derivationR "B" ["D"; "B"]%cpp_name q -*
       Q (Vptr (p ,, base_to_derived "D" ["B"]%cpp_name)) free))
    |-- wp_operand tu ρ (Ecast (Cdynamic (Tptr (Tnamed "D"))) e) Q.
  Proof.
    move=> He Hp. rewrite -wp_operand_cast_dynamic_ptr He /=.
    iIntros "wp". iApply (wp_operand_wand with "wp").
    iIntros (v free) "(-> & D & HQ)". iExists p. iSplit; first done.
    rewrite bool_decide_false //. iExists ["D"; "B"]%cpp_name. iSplit.
    - iExists q. iFrame "D". by iSplit.
    - rewrite dyncast_down_D. by iApply "HQ".
  Qed.

  (** <<dynamic_cast<const void*>(b)>>: the most-derived object. *)
  Lemma wp_dynamic_cast_void e (p : ptr) q Q :
    type_of e = Tptr (Tnamed "B") -> p <> nullptr ->
    wp_operand tu ρ e (fun v free =>
      [| v = Vptr p |] ** p |-> derivationR "B" ["D"; "B"]%cpp_name q **
      (p |-> derivationR "B" ["D"; "B"]%cpp_name q -*
       Q (Vptr (p ,, base_to_derived "D" ["B"]%cpp_name)) free))
    |-- wp_operand tu ρ (Ecast (Cdynamic (Tptr (Tconst Tvoid))) e) Q.
  Proof.
    move=> He Hp. rewrite -wp_operand_cast_dynamic_void He /=.
    iIntros "wp". iApply (wp_operand_wand with "wp").
    iIntros (v free) "(-> & D & HQ)". iExists p. iSplit; first done.
    rewrite bool_decide_false //. iExists ["D"; "B"]%cpp_name. iSplit.
    - iExists q. iFrame "D". by iSplit.
    - rewrite (path_shape_of_ok source MOD "D"%cpp_name ["B"]%cpp_name NvPath); last by vm_compute.
      by iApply "HQ".
  Qed.

  (** A null operand gives null. *)
  Lemma wp_dynamic_cast_null e Q :
    type_of e = Tptr (Tnamed "B") ->
    wp_operand tu ρ e (fun v free => [| v = Vptr nullptr |] ** Q (Vptr nullptr) free)
    |-- wp_operand tu ρ (Ecast (Cdynamic (Tptr (Tnamed "D"))) e) Q.
  Proof.
    move=> He. rewrite -wp_operand_cast_dynamic_ptr He /=.
    iIntros "wp". iApply (wp_operand_wand with "wp").
    iIntros (v free) "(-> & HQ)". iExists nullptr. iSplit; first done.
    by rewrite bool_decide_true.
  Qed.
End rules.

(** * Classes with virtual bases

    The results below are the results of clang 22 and gcc 14 (x86_64 Linux)
    for the same hierarchy, for a complete object of the most-derived class
    and, for [L], during its constructor. *)
cpp.prog vsource prog cpp:{{
  struct VB { virtual ~VB() {} };
  struct L : virtual VB {};
  struct R : virtual VB {};
  struct G : L, R {};          // one [VB] subobject
  struct X { virtual ~X() {} };
  struct H : X, virtual VB {};
  struct PV : private virtual VB {};
  struct Q2 : PV, virtual VB {};   // [VB] is public in [Q2], not in [PV]
  struct A { virtual ~A() {} };
  struct NA : A {};
  struct AV : virtual A {};
  struct Y { virtual ~Y() {} };
  struct AM : NA, AV, Y {};    // a non-virtual and a virtual [A]
  struct B { virtual ~B() {} };
  struct V : B {};
  struct LV : private virtual V {};
  struct D : LV, virtual V {};
  struct V2 : B {};
  struct E : virtual V2 {};
  struct V0 { virtual ~V0() {} };
  struct V1 { virtual ~V1() {} };
  struct C2 : virtual V1, virtual V0 {};
  struct C3 : private virtual V1 {};
  struct C4 : C2, private virtual V0, private C3 {};
}}.

Section vdyncast.
  Context {σ : genv}.
  #[local] Notation dc mdc target := (dyncast_in vsource mdc%cpp_name target%cpp_name).

  (** Downcasts from a virtual base ([expr.dynamic.cast]/9.1). The result
      is located from the [G] object, which the client finds with
      [vbase_ptr]. *)
  Example vdown_G : dc ["G"; "VB"] "G" =
    Some (Some (DcPhase "G" (Some "VB", []) (None, [])))%cpp_name.
  Proof. by vm_compute. Qed.
  (** [L] and [R] both contain the [VB] subobject, but there is one [L]. *)
  Example vdown_L : dc ["G"; "VB"] "L" =
    Some (Some (DcPhase "G" (Some "VB", []) (None, ["L"])))%cpp_name.
  Proof. by vm_compute. Qed.
  (** During the constructor of [L], the [L] object is the most-derived
      object ([class.cdtor]/6). *)
  Example vdown_L_ctor : dc ["L"; "VB"] "L" =
    Some (Some (DcPhase "L" (Some "VB", []) (None, [])))%cpp_name.
  Proof. by vm_compute. Qed.

  (** Crosscasts ([expr.dynamic.cast]/9.2). In the non-virtual part, the
      offset is static, as for classes without virtual bases. *)
  Example vcross_R : dc ["G"; "L"] "R" =
    Some (Some (DcOffset (base_to_derived "G" ["L"]%cpp_name ,, derived_to_base "G" ["R"]%cpp_name))).
  Proof. by vm_compute. Qed.
  Example vcross_VB : dc ["H"; "X"] "VB" =
    Some (Some (DcPhase "H" (None, ["X"]) (Some "VB", [])))%cpp_name.
  Proof. by vm_compute. Qed.
  Example vcross_X : dc ["H"; "VB"] "X" =
    Some (Some (DcPhase "H" (Some "VB", []) (None, ["X"])))%cpp_name.
  Proof. by vm_compute. Qed.
  (** [NA] derives from [A], but not from the virtual [A] of [AM]. *)
  Example vcross_NA : dc ["AM"; "A"] "NA" =
    Some (Some (DcPhase "AM" (Some "A", []) (None, ["NA"])))%cpp_name.
  Proof. by vm_compute. Qed.

  (** Ambiguous target: [AM] has a non-virtual and a virtual [A]. *)
  Example vambiguous : dc ["AM"; "Y"] "A" = Some None.
  Proof. by vm_compute. Qed.

  (** A non-public virtual base. *)
  Example vprivate : dc ["PV"; "VB"] "PV" = Some None.
  Proof. by vm_compute. Qed.

  (** A downcast to a class that derives from the operand's class through
      a virtual base: all the paths from [E] to [V2] are public. *)
  Example vdown_E : dc ["E"; "V2"; "B"] "E" =
    Some (Some (DcPhase "E" (Some "V2", ["B"]) (None, [])))%cpp_name.
  Proof. by vm_compute. Qed.

  (** Undetermined casts ([cast_ok]). [D] derives from [B] through its
      virtual base [V], which is a private base of [LV] and a public base of
      [D]: cpp2v lists [V] in [vs_mixed_access_vbases] of [D]. For the [B]
      subobject of a [D], <<dynamic_cast<D*>>> gives the [D] object with
      gcc, and a null pointer with clang. *)
  Example D_mixed :
    (fun g => match g with
              | Gvstruct vs => Some (vs.(vs_nonpublic_vbases), vs.(vs_mixed_access_vbases))
              | _ => None
              end) <$> vsource.(types) !! "D"%cpp_name
    = Some (Some ([], ["V"]))%cpp_name.
  Proof. by vm_compute. Qed.
  Example vhint : dc ["D"; "V"; "B"] "D" = None.
  Proof. by vm_compute. Qed.
  (** A public and a non-public path reach [V1] and [V0] in [C4]. For the
      [V1] subobject of a complete [C4], <<dynamic_cast<V0*>>> gives a null
      pointer with libstdc++, and the [V0] subobject with libc++abi
      ([vbase_public]). *)
  Example vmixed : dc ["C4"; "V1"] "V0" = None.
  Proof. by vm_compute. Qed.
  (** For the same reason, casts from the [VB] of a [Q2] are undetermined:
      [Q2] reaches [VB] through the private base [PV] and directly. Clang
      and gcc give the standard results here: the [Q2] object for
      <<dynamic_cast<Q2*>>>, and the [PV] subobject for
      <<dynamic_cast<PV*>>> (/9.2: [VB] and [PV] are public bases of [Q2]). *)
  Example vmixed_Q2 : dc ["Q2"; "VB"] "Q2" = None.
  Proof. by vm_compute. Qed.
  Example vmixed_PV : dc ["Q2"; "VB"] "PV" = None.
  Proof. by vm_compute. Qed.
  (** An upcast: cpp2v prints it as [Cderived2base]. *)
  Example vupcast : dc ["G"; "L"] "VB" = None.
  Proof. by vm_compute. Qed.
End vdyncast.

Section vrules.
  Context `{Σ : cpp_logic} {σ : genv} (MOD : vsource ⊧ σ).
  Context (tu : translation_unit) (ρ : region).
  #[local] Set Default Proof Using "MOD".

  Lemma dyncast_vdown_G : dyncast ["G"; "VB"]%cpp_name "G"%cpp_name =
    Some (Some (DcPhase "G" (Some "VB", []) (None, [])))%cpp_name.
  Proof. apply: (tu_dyncast_ok vsource MOD). by vm_compute. Qed.

  (** <<dynamic_cast<G*>(vb)>> for a [vb] of the [VB] subobject of a [G]:
      the client gives the [G] object [pg] with [vbase_ptr], and shows that
      it has the path [["G"]]. *)
  Lemma wp_dynamic_cast_vbase_down e (p pg : ptr) q qg Q :
    type_of e = Tptr (Tnamed "VB") -> p <> nullptr ->
    wp_operand tu ρ e (fun v free =>
      [| v = Vptr p |] ** p |-> derivationR "VB" ["G"; "VB"]%cpp_name q **
      vbase_ptr "G" "VB" pg p ** pg |-> derivationR "G" ["G"]%cpp_name qg **
      (p |-> derivationR "VB" ["G"; "VB"]%cpp_name q -* Q (Vptr pg) free))
    |-- wp_operand tu ρ (Ecast (Cdynamic (Tptr (Tnamed "G"))) e) Q.
  Proof.
    move=> He Hp. rewrite -wp_operand_cast_dynamic_ptr He /=.
    iIntros "wp". iApply (wp_operand_wand with "wp").
    iIntros (v free) "(-> & D & #V & G & HQ)". iExists p. iSplit; first done.
    rewrite bool_decide_false //. iExists ["G"; "VB"]%cpp_name. iSplit.
    - iExists q. iFrame "D". by iSplit.
    - rewrite dyncast_vdown_G /= offset_ptr_id. iExists pg. iFrame "V". iSplit.
      + iExists qg. by iFrame "G".
      + rewrite /dyncast_tgt /= offset_ptr_id. by iApply "HQ".
  Qed.

  Lemma dyncast_vcross_VB : dyncast ["H"; "X"]%cpp_name "VB"%cpp_name =
    Some (Some (DcPhase "H" (None, ["X"]) (Some "VB", [])))%cpp_name.
  Proof. apply: (tu_dyncast_ok vsource MOD). by vm_compute. Qed.

  (** <<dynamic_cast<VB*>(x)>> for an [x] of the [X] subobject of an [H]:
      the [H] object is at a static offset from [x], and the client gives
      its [VB] subobject with [vbase_ptr]. *)
  Lemma wp_dynamic_cast_vbase_cross e (p pv : ptr) q Q :
    type_of e = Tptr (Tnamed "X") -> p <> nullptr ->
    wp_operand tu ρ e (fun v free =>
      [| v = Vptr p |] ** p |-> derivationR "X" ["H"; "X"]%cpp_name q **
      vbase_ptr "H" "VB" (p ,, base_to_derived "H" ["X"]%cpp_name) pv **
      (p |-> derivationR "X" ["H"; "X"]%cpp_name q -* Q (Vptr pv) free))
    |-- wp_operand tu ρ (Ecast (Cdynamic (Tptr (Tnamed "VB"))) e) Q.
  Proof.
    move=> He Hp. rewrite -wp_operand_cast_dynamic_ptr He /=.
    iIntros "wp". iApply (wp_operand_wand with "wp").
    iIntros (v free) "(-> & D & #V & HQ)". iExists p. iSplit; first done.
    rewrite bool_decide_false //. iExists ["H"; "X"]%cpp_name. iSplit.
    - iExists q. iFrame "D". by iSplit.
    - rewrite dyncast_vcross_VB /= /dyncast_tgt /=. iExists pv. iFrame "V".
      rewrite offset_ptr_id. by iApply "HQ".
  Qed.
End vrules.
