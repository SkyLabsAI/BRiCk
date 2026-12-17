(*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)
Require Import skylabs.iris.extra.proofmode.proofmode.
Require Import skylabs.lang.cpp.cpp.
Require Import skylabs.lang.cpp.logic.dispatch.
Require Import skylabs.lang.cpp.parser.plugin.cpp2v.
Require Import skylabs.iris.extra.bi.errors.

(** * Virtual dispatch through a virtual base

    The identity path of a virtual base [VB], set by a constructor or a
    destructor of [phase], is [[phase; VB]]. Dispatch on it searches the
    final overrider among the subobjects of the [phase] object that contain
    the [VB] subobject ([class.virtual]/2, [class.cdtor]/4). *)

cpp.prog source prog cpp:{{
  struct VB { virtual int f() { return 0; } virtual ~VB() {} };
  struct L : virtual VB { int f() override { return 1; } };
  struct R : virtual VB { };
  struct G : L, R { };
  struct H : virtual VB { int f() override { return 2; } };
  struct K : L, H { int f() override { return 3; } };
  struct M : virtual L { };
  struct N : M, virtual R { };
  struct X { virtual int g() { return 4; } virtual ~X() {} };
  struct P : X, virtual VB { int g() override { return 5; } };
  struct B2 : virtual VB { int f() override = 0; };
  struct D2 : B2 { int f() override { return 7; } };
}}.

#[local] Notation vd path fn := (dispatch.tu_vdispatch source "VB" path%cpp_name fn%cpp_name).

(** In a complete [G], the overrider is [L::f], in the [L] subobject of [G],
    which is not on the path. This refutes a dispatch that walks only the
    path (it would give [VB::f]): witness 1 of agent-docs/vbases-with-vtables.md.
    [resolve_G_f] below gives [this] as [pg ,, o_base G L], the offset in [G],
    not in a complete [L] (witness 4). *)
Example G_f : vd ["G"; "VB"] "VB::f()" =
  Some (dispatch.VAbove "G" "VB" [] None ["L"] "L" "L::f()")%cpp_name.
Proof. by vm_compute. Qed.

(** The naive results the witnesses refute do not hold. *)
Goal vd ["G"; "VB"] "VB::f()" = Some (dispatch.VHere "VB" [] "VB::f()")%cpp_name.
Proof. Fail by vm_compute. Abort.
Goal vd ["G"; "VB"] "VB::f()" =
  Some (dispatch.VAbove "G" "VB" [] (Some "L") [] "L" "L::f()")%cpp_name.
Proof. Fail by vm_compute. Abort.
Goal vd ["L"; "VB"] "VB::f()" = Some (dispatch.VHere "VB" [] "VB::f()")%cpp_name.
Proof. Fail by vm_compute. Abort.

(** During the constructor or destructor of [L] (as a base of [G] or
    complete), the [L] object is the most-derived object: witnesses 2 and 3
    (the identity transitions settle [VB] to [["L"; "VB"]] at these points). *)
Example L_f : vd ["L"; "VB"] "VB::f()" =
  Some (dispatch.VAbove "L" "VB" [] None [] "L" "L::f()")%cpp_name.
Proof. by vm_compute. Qed.

(** During the constructor of [R], no class overrides [VB::f]. *)
Example R_f : vd ["R"; "VB"] "VB::f()" = Some (dispatch.VHere "VB" [] "VB::f()")%cpp_name.
Proof. by vm_compute. Qed.

(** [L::f] and [H::f] both override [VB::f]; [K::f] is the unique final
    overrider. *)
Example K_f : vd ["K"; "VB"] "VB::f()" =
  Some (dispatch.VAbove "K" "VB" [] None [] "K" "K::f()")%cpp_name.
Proof. by vm_compute. Qed.

(** The overrider is in [L], a virtual base of [N]. *)
Example N_f : vd ["N"; "VB"] "VB::f()" =
  Some (dispatch.VAbove "N" "VB" [] (Some "L") [] "L" "L::f()")%cpp_name.
Proof. by vm_compute. Qed.

(** No dispatch to the destructor of a class with virtual bases: its function
    is the destructor of a base subobject, which does not destroy the virtual
    bases, while <<vb->~VB()>> destroys the complete object. *)
Example G_dtor : vd ["G"; "VB"] "VB::~VB()" = None.
Proof. by vm_compute. Qed.

(** A pure final overrider: the call during the constructor of [B2] is
    undefined ([class.abstract]/6), and dispatch gives [None]. In a complete
    [D2], [D2::f] overrides it. *)
Example B2_f : vd ["B2"; "VB"] "VB::f()" = None.
Proof. by vm_compute. Qed.
Example D2_f : vd ["D2"; "VB"] "VB::f()" =
  Some (dispatch.VAbove "D2" "VB" [] None [] "D2" "D2::f()")%cpp_name.
Proof. by vm_compute. Qed.

(** Stage 2: dispatch along a non-virtual step of a class with virtual bases. *)
Example P_g : dispatch.tu_dispatch source "X" ["P"; "X"]%cpp_name "X::g()"%cpp_name =
  Some ("P", ["X"], "P::g()")%cpp_name.
Proof. by vm_compute. Qed.
(** As above, <<x->~X()>> does not dispatch to [P::~P()]. *)
Example P_dtor : dispatch.tu_dispatch source "X" ["P"; "X"]%cpp_name "X::~X()"%cpp_name = None.
Proof. by vm_compute. Qed.

(** Witness 9: between the end of a base's constructor and the vptr write of
    the enclosing constructor, the token of [VB] is unsettled (the empty
    path), and there is no dispatch. *)
Example unsettled_none : vd [] "VB::f()" = None.
Proof. by vm_compute. Qed.
Goal vd [] "VB::f()" = Some (dispatch.VAbove "G" "VB" [] None ["L"] "L" "L::f()")%cpp_name.
Proof. Fail by vm_compute. Abort.
Example unsettled_dispatch_none :
  dispatch.tu_dispatch source "VB" [] "VB::f()"%cpp_name = None.
Proof. by vm_compute. Qed.

(** [dispatch] does not go through a virtual base. *)
Example G_f_nv : dispatch.tu_dispatch source "VB" ["G"; "VB"]%cpp_name "VB::f()"%cpp_name = None.
Proof. by vm_compute. Qed.

(** Only the first step of a path can go to a virtual base. *)
Example shape_vb : dispatch.path_shape_of source "G" ["VB"]%cpp_name = Some (dispatch.VbPath "VB" []).
Proof. by vm_compute. Qed.
Example shape_nv : dispatch.path_shape_of source "G" ["L"]%cpp_name = Some dispatch.NvPath.
Proof. by vm_compute. Qed.
Example shape_bad : dispatch.path_shape_of source "G" ["L"; "VB"]%cpp_name = None.
Proof. by vm_compute. Qed.

Section rules.
  Context `{Σ : cpp_logic} {σ : genv} (MOD : source ⊧ σ).
  Context (tu : translation_unit) (ρ : region).
  #[local] Set Default Proof Using "MOD".

  (** A virtual call of [VB::f] on the [VB] subobject of a complete [G] calls
      [L::f] on the [L] subobject. The client gives the location of the [G]
      object with [vbase_ptr], and shows that it is the object with the path
      [["G"]]. *)
  Lemma resolve_G_f (p pg : ptr) q qg (K : ptr -> globname -> ptr -> mpred) :
    p |-> derivationR "VB"%cpp_name ["G"; "VB"]%cpp_name q ** vbase_ptr "G"%cpp_name "VB"%cpp_name pg p **
      pg |-> derivationR "G"%cpp_name ["G"]%cpp_name qg **
      K (_global "L::f()"%cpp_name) "L"%cpp_name (pg ,, derived_to_base "G"%cpp_name ["L"]%cpp_name)
    |-- resolve_virtual p "VB"%cpp_name "VB::f()"%cpp_name K.
  Proof.
    rewrite -(resolve_virtual_vbase source MOD _ _ _ _ _ _ G_f).
    iIntros "(D & #V & G & K)". iSplit.
    - iExists q. iFrame "D". by iSplit.
    - rewrite /vimpl_call /= offset_ptr_id. iExists pg. iFrame "V". iSplit.
      + iExists qg. by iFrame "G".
      + by iFrame "K".
  Qed.

  (** <<dynamic_cast<const void*>(vb)>> on the [VB] subobject of a [G]: the [G]
      object. *)
  Lemma wp_dynamic_cast_void_vbase e (p pg : ptr) q qg Q :
    type_of e = Tptr (Tnamed "VB") -> p <> nullptr ->
    wp_operand tu ρ e (fun v free =>
      [| v = Vptr p |] ** p |-> derivationR "VB"%cpp_name ["G"; "VB"]%cpp_name q **
      vbase_ptr "G"%cpp_name "VB"%cpp_name pg p ** pg |-> derivationR "G"%cpp_name ["G"]%cpp_name qg **
      (p |-> derivationR "VB"%cpp_name ["G"; "VB"]%cpp_name q -* Q (Vptr pg) free))
    |-- wp_operand tu ρ (Ecast (Cdynamic (Tptr (Tconst Tvoid))) e) Q.
  Proof.
    move=> He Hp. rewrite -wp_operand_cast_dynamic_void He /=.
    iIntros "wp". iApply (wp_operand_wand with "wp").
    iIntros (v free) "(-> & D & #V & G & HQ)". iExists p. iSplit; first done.
    rewrite bool_decide_false //. iExists ["G"; "VB"]%cpp_name. iSplit.
    - iExists q. iFrame "D". by iSplit.
    - rewrite (path_shape_of_ok source MOD "G"%cpp_name ["VB"]%cpp_name (VbPath "VB"%cpp_name []));
        last by vm_compute.
      rewrite /= offset_ptr_id. iExists pg. iFrame "V". iSplit.
      + iExists qg. by iFrame "G".
      + by iApply "HQ".
  Qed.
End rules.

(** * Virtual calls through an implicit conversion to a virtual base

    [class.cdtor]/4: in the constructor of [SB] for [SD : SA, SB] (both
    derive virtually from [SV]), the call <<a->f()>> on the [SA] subobject is
    undefined, while <<static_cast<SV*>(this)->f()>> is defined. Both reach
    the same [SV] subobject; only the object expression differs. *)
cpp.prog recv prog cpp:{{
  struct SV { virtual int f() { return 0; } };
  struct SW : SV { };
  struct SA : virtual SW { };
  int implicit_ptr(SA* a) { return a->f(); }
  int implicit_ref(SA& a) { return a.f(); }
  int explicit_cast(SA* a) { return static_cast<SW*>(a)->f(); }
  struct SM { SA m; };
  int conditional(bool c, SA* a, SA* b) { return (c ? a : b)->f(); }
  int member(SM& x) { return x.m.f(); }
  int member_ptr(SM* x) { return x->m.f(); }
}}.

#[local] Definition receiver_of (fn : obj_name) : option receiver_shape :=
  match recv.(symbols) !! fn with
  | Some (Ofunction f) =>
      match f.(f_body) with
      | Some (Impl (Sseq [Sreturn (Some (Emember_call _ (inl (_, ct, _)) obj _))])) =>
          Some (receiver_shape_of ct obj)
      | _ => None
      end
  | _ => None
  end.

Example recv_implicit_ptr :
  (fun r => match r with RVbase _ _ (Some _) => true | _ => false end) <$>
    receiver_of "implicit_ptr(SA*)"%cpp_name = Some true.
Proof. by vm_compute. Qed.
Example recv_implicit_ref :
  (fun r => match r with RVbase _ _ (Some _) => true | _ => false end) <$>
    receiver_of "implicit_ref(SA&)"%cpp_name = Some true.
Proof. by vm_compute. Qed.
Example recv_explicit : receiver_of "explicit_cast(SA*)"%cpp_name = Some RPlain.
Proof. by vm_compute. Qed.

(** The condition is about the object that the object expression designates
    ([class.cdtor]/4 since CWG 1202), whatever the expression is: the rules
    evaluate the unconverted expression [e0] to a pointer and check its
    token. So a conditional and member accesses are [RVbase] like a plain
    variable, with the whole unconverted expression as [e0]. *)
#[local] Definition rvbase_e0 (fn : obj_name) : option Expr :=
  receiver_of fn ≫= fun r => match r with RVbase e0 _ _ => Some e0 | _ => None end.
Example recv_conditional :
  (fun e => match e with Ecast Cl2r (Eif _ _ _ _) => true | _ => false end) <$>
    rvbase_e0 "conditional(bool, SA*, SA*)"%cpp_name = Some true.
Proof. by vm_compute. Qed.
Example recv_member :
  (fun e => match e with Emember false _ _ _ _ => true | _ => false end) <$>
    rvbase_e0 "member(SM&)"%cpp_name = Some true.
Proof. by vm_compute. Qed.
Example recv_member_ptr :
  (fun e => match e with Emember true _ _ _ _ => true | _ => false end) <$>
    rvbase_e0 "member_ptr(SM*)"%cpp_name = Some true.
Proof. by vm_compute. Qed.

Section receiver.
  Context `{Σ : cpp_logic} {σ : genv}.

  (** A receiver whose token is unsettled (a built sibling of the object
      under construction) gives no call. *)
  Lemma vbase_invoke_unsettled arrow e0 vty nv cls invoke (pa : ptr) derived vbase q args K :
    receiver_class arrow (type_of e0) = Some derived ->
    receiver_class arrow vty = Some vbase ->
    pa |-> derivationR derived [] q ** vbase_invoke arrow e0 vty nv cls invoke pa args K |-- False.
  Proof.
    move=> H0 Hv. rewrite /vbase_invoke H0 Hv. cbv zeta.
    destruct (match nv with | Some _ => _ | None => _ end) as [off|]; last first.
    { rewrite {1}ERROR_elim. iIntros "[_ []]". }
    iIntros "[T (%pvb & %path & %q' & _ & T' & W)]".
    iDestruct (observe_2 [| [] = path /\ derived = derived |] with "T T'") as %[<- _].
    iDestruct ("W" with "T'") as "[(%path' & %q'' & _ & %Hne & _) _]".
    by case: Hne.
  Qed.
End receiver.

(** * Pure final overriders (classes without virtual bases)

    During the constructor of [PA], a virtual call of [PA::f] is undefined
    ([class.abstract]/6), even if [PA::f] has a definition: [get_impl] gives
    nothing. In a complete [PB], [PB::f] overrides it. *)
cpp.prog pure prog cpp:{{
  struct PA { virtual int f() = 0; };
  int PA::f() { return 0; }
  struct PB : PA { int f() override { return 1; } };
}}.

Section pure.
  Context {σ : genv}.

  Example pure_none : tu_get_impl pure "PA"%cpp_name ["PA"]%cpp_name "PA::f()"%cpp_name = None.
  Proof. by vm_compute. Qed.
  Example pure_overridden :
    (fun '(_, cls, _) => cls) <$>
      tu_get_impl pure "PA"%cpp_name ["PB"; "PA"]%cpp_name "PA::f()"%cpp_name
    = Some "PB"%cpp_name.
  Proof. by vm_compute. Qed.
End pure.

(** * Destructor calls on classes with virtual bases

    An explicit destructor call destroys the complete object, virtual bases
    included; [wp_operand_member_call_dtor_complete] covers it and asks for
    [completeR]. Its conclusion matches the calls that cpp2v prints. *)
cpp.prog dtors prog cpp:{{
  struct DV { virtual ~DV() {} };
  struct DD : virtual DV { };
  void direct(DD& d) { d.~DD(); }
  void qualified(DD& d) { d.DD::~DD(); }
  void virt(DV* v) { v->~DV(); }
  void del(DV* v) { delete v; }
}}.

#[local] Definition dtor_call_of (fn : obj_name) : option (dispatch_type * bool) :=
  match dtors.(symbols) !! fn with
  | Some (Ofunction f) =>
      match f.(f_body) with
      | Some (Impl (Sseq [Sexpr (Emember_call _ (inl (Nscoped _ Ndtor, ct, _)) obj [])])) =>
          Some (ct, match receiver_shape_of ct obj with RPlain => true | _ => false end)
      | _ => None
      end
  | _ => None
  end.

Example dtor_virtual : dtor_call_of "virt(DV*)"%cpp_name = Some (Virtual, true).
Proof. by vm_compute. Qed.
(** The direct call is not [explicit_dtor_ok]: only the new rule applies. *)
Example dtor_direct_not_general :
  explicit_dtor_ok dtors Direct "DD::~DD()"%cpp_name = false.
Proof. by vm_compute. Qed.
(** Through a reference, <<d.~DD()>> dispatches virtually; a qualified call
    is direct. *)
Example dtor_reference : dtor_call_of "direct(DD&)"%cpp_name = Some (Virtual, true).
Proof. by vm_compute. Qed.
Example dtor_qualified : dtor_call_of "qualified(DD&)"%cpp_name = Some (Direct, true).
Proof. by vm_compute. Qed.

Section dtor_rules.
  Context `{Σ : cpp_logic} {σ : genv} (MOD : dtors ⊧ σ).

  (** <<v->~DV()>> on the [DV] subobject of a complete [DD] destroys the
      complete [DD] ([wp_destroy_vstruct], which asks for [completeR]). *)
  Lemma virtual_dtor_destroys_complete (v pd : ptr) q q' vs (K : ptr -> epred) :
    dtors.(types) !! "DD"%cpp_name = Some (Gvstruct vs) ->
    v |-> derivationR "DV"%cpp_name ["DD"; "DV"]%cpp_name q **
    vbase_ptr "DD"%cpp_name "DV"%cpp_name pd v **
    pd |-> derivationR "DD"%cpp_name ["DD"]%cpp_name q' **
    wp_destroy_vstruct dtors "DD" vs pd (Forall r : ptr, r |-> primR Tvoid 1$m Vvoid -* K r)
    |-- dtor_complete_invoke dtors Virtual "DV" v [] K.
  Proof using MOD.
    move=> Hvs. rewrite /dtor_complete_invoke /with_complete_obj /with_mdc.
    iIntros "(D & #V & T & W)". iExists ["DD"; "DV"]%cpp_name. iSplit.
    - iExists q. iFrame "D". by iSplit.
    - rewrite (path_shape_of_ok dtors MOD "DD"%cpp_name ["DV"]%cpp_name (VbPath "DV" []));
        last by vm_compute.
      cbv beta iota zeta. rewrite [base_to_derived _ []]/= offset_ptr_id.
      iExists pd. iFrame "V". iSplit.
      + iExists q'. by iFrame "T".
      + by rewrite Hvs.
  Qed.
End dtor_rules.
