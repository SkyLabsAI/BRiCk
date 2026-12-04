(*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)

(** Classes with virtual bases: [Rep]s, and the rules for their
    constructors and destructors, on a diamond.

    Each constructor and destructor has a single specification, which
    covers the non-virtual part of the object and borrows the virtual
    base. Here we check that
    - the constructor and destructor of [G] satisfy theirs
      ([G_ctor_ok], [G_dtor_ok]): the one virtual base is lent to [L],
      taken back, lent to [R], and taken back;
    - a complete [G] can be constructed and destroyed from them
      ([G_complete_ok], [G_destroy_ok]): only there is the virtual base
      constructed and destroyed;
    - what is not supported is stuck (the end of the file). *)
Require Import skylabs.iris.extra.proofmode.proofmode.
Require Import skylabs.iris.extra.bi.errors.
Require Import skylabs.lang.cpp.logic.
Require Import skylabs.lang.cpp.logic.func.
Require Import skylabs.lang.cpp.logic.call.
Require Import skylabs.lang.cpp.logic.vstruct_layout.
Require Import skylabs.lang.cpp.parser.plugin.cpp2v.

cpp.prog source prog cpp:{{{
struct VB { int v; VB() {} };
struct L : virtual VB { L() {} };
struct R : virtual VB { R() {} };
struct G : L, R { int g; G() {} };
void test() { G g; }
}}}.

Section with_cpp.
  Context `{Σ : cpp_logic} {σ : genv}.
  Hypothesis Hσ : source ⊧ σ.

  Definition VBR (q : cQp.t) : Rep := _field "VB::v" |-> uninitR Tint q.
  (** A pre-[Rep] is the non-virtual part: [structR], the identity token
      ([derivationR], whose [path] starts with the dynamic type) and the
      members; for [G], also its non-virtual bases [L] and [R], with paths
      [path ++ [base]]. The full [Rep] adds the virtual base. [VB] has no
      vtable, so it has no token. *)
  Definition L_pre (path : list globname) (q : cQp.t) : Rep :=
    structR "L" q ** derivationR "L" path q.
  Definition LR (path : list globname) (q : cQp.t) : Rep :=
    L_pre path q ** vbaseR "L" "VB" (VBR q).
  Definition R_pre (path : list globname) (q : cQp.t) : Rep :=
    structR "R" q ** derivationR "R" path q.
  Definition RR (path : list globname) (q : cQp.t) : Rep :=
    R_pre path q ** vbaseR "R" "VB" (VBR q).
  Definition G_pre (path : list globname) (q : cQp.t) : Rep :=
    _base "G" "L" |-> L_pre (path ++ ["L"%cpp_name]) q ** _base "G" "R" |-> R_pre (path ++ ["R"%cpp_name]) q **
    structR "G" q ** derivationR "G" path q ** _field "G::g" |-> uninitR Tint q.
  Definition GR (path : list globname) (q : cQp.t) : Rep :=
    G_pre path q ** vbaseR "G" "VB" (VBR q).

  (** A full [Rep] is fractional, although it hides where the virtual
      base is. *)
  #[local] Instance VBR_cfractional : CFractional VBR.
  Proof. rewrite /VBR. apply _. Qed.
  #[local] Instance GR_cfractional path : CFractional (GR path).
  Proof. rewrite /GR /G_pre /L_pre /R_pre. apply _. Qed.

  (* The single specification of a constructor: it borrows the virtual base. *)
  Definition ctor_spec (cls : globname) (cnd : obj_name) (pre post : Rep) : mpred :=
    □ Forall (this : ptr) (Q : ptr -> epred),
      this |-> nv_tblockR cls 1$m ** this |-> pre **
      (Forall p : ptr, p |-> primR Tvoid 1$m Vvoid -* this |-> post -* Q p)
      -* wp_fptr (type_of_value (Oconstructor
            (Build_Ctor cls nil CC_C Ar_Definite exception_spec.MayThrow None))) (_global cnd) [this] Q.

  (** The identity tokens of the diamond. [derivationsR] unfolds by fuel,
      which [source ⊧ σ] bounds from below. *)
  Lemma fuel_ge : 2 <= NM.cardinal (types (genv_tu σ)).
  Proof using Hσ.
    etrans; last by apply type_table_le_cardinal, types_compat, genv_compat_submodule, Hσ.
    vm_compute. lia.
  Qed.

  Ltac ids := rewrite /derivationsR /unsettledR; move: fuel_ge;
    case: (NM.cardinal _) => [|[|f]] ?; [lia|lia|]; cbn;
    rewrite ?_at_sep ?_at_offsetR ?_at_emp ?left_id ?right_id.

  Lemma ids_G (p : ptr) path q :
    p |-> derivationsR source true "G" path q -|-
    p |-> derivationR "G" path q **
    p ,, _base "G" "L" |-> derivationR "L" (path ++ ["L"%cpp_name]) q **
    p ,, _base "G" "R" |-> derivationR "R" (path ++ ["R"%cpp_name]) q.
  Proof using Hσ. ids. reflexivity. Qed.
  Lemma unsettled_G (p : ptr) q :
    p |-> unsettledR source false "G" q -|-
    p ,, _base "G" "L" |-> derivationR "L" [] q **
    p ,, _base "G" "R" |-> derivationR "R" [] q.
  Proof using Hσ. ids. reflexivity. Qed.
  Lemma ids_L (p : ptr) path q :
    p |-> derivationsR source true "L" path q -|- p |-> derivationR "L" path q.
  Proof using Hσ. ids. reflexivity. Qed.
  Lemma unsettled_L (p : ptr) q :
    p |-> unsettledR source true "L" q -|- p |-> derivationR "L" [] q.
  Proof using Hσ. ids. reflexivity. Qed.
  Lemma ids_R (p : ptr) path q :
    p |-> derivationsR source true "R" path q -|- p |-> derivationR "R" path q.
  Proof using Hσ. ids. reflexivity. Qed.
  Lemma unsettled_R (p : ptr) q :
    p |-> unsettledR source true "R" q -|- p |-> derivationR "R" [] q.
  Proof using Hσ. ids. reflexivity. Qed.
  Lemma ids_VB (p : ptr) path q :
    p |-> derivationsR source true "VB" path q -|- emp.
  Proof using Hσ. ids. reflexivity. Qed.
  Lemma unsettled_VB (p : ptr) q :
    p |-> unsettledR source true "VB" q -|- emp.
  Proof using Hσ. ids. reflexivity. Qed.

  (** One step of a virtual-base identity transition (see
      [wp_unsettle_vbases] and the others): [VB] has no token. *)
  Ltac vb_step V :=
    unfold wp_unsettle_vbases, wp_resettle_vbases, wp_enter_vbases, wp_leave_vbases;
    cbn [vbases_identity List.map fst vs_vbases];
    iExists _; iFrame V;
    unfold vbase_settledR, vbase_unsettledR, vbase_ownR; rewrite ?ids_VB ?unsettled_VB;
    iSplitR; [done|]; iIntros "_".

  Lemma G_ctor_ok (this : ptr) (Q : ptr -> epred) ctor :
    source.(symbols) !! "G::G()"%cpp_name = Some (Oconstructor ctor) ->
    ctor_spec "L" "L::L()" (vbaseR "L" "VB" (VBR 1$m)) (LR ["L"%cpp_name] 1$m) **
    ctor_spec "R" "R::R()" (vbaseR "R" "VB" (VBR 1$m)) (RR ["R"%cpp_name] 1$m) **
    this |-> nv_tblockR "G" 1$m ** this |-> vbaseR "G" "VB" (VBR 1$m) **
    (Forall p : ptr, p |-> primR Tvoid 1$m Vvoid -* this |-> GR ["G"%cpp_name] 1$m -* Q p)
    |-- wp_ctor source ctor [this] Q.
  Proof using Hσ.
    intros [= <-]. iIntros "(#SL & #SR & B & VB & HQ)".
    iApply wp_ctor_intro. cbn.
    iFrame "B". iModIntro.
    iDestruct (_at_vbaseR with "VB") as (pvb) "[#V VB]".
    (* the virtual base is unsettled first *)
    vb_step "V".
    rewrite /wp_vstruct_initializer_list ?vbase_facts_down.unlock ?wp_base_ctor_call.unlock.
    repeat (case_bool_decide; try congruence).
    iIntros "_".
    (* [L]: its virtual base is the one of [G]. *)
    rewrite /wpi_nv_bases /= ?vbase_facts_down.unlock ?wp_base_ctor_call.unlock /=.
    iExists pvb. iFrame "V". iIntros "#VL".
    rewrite /ctor_fun_type /=.
    do 2 (erewrite glob_def_genv_compat_vstruct; last by vm_compute). cbn.
    rewrite /wp_args /= /nd_seqs /= /wp.Mret.
    iIntros "!> BL". vb_step "VL". iApply "SL". iFrame "BL".
    iSplitL "VB". { iApply (vbaseR_intro with "VL VB"). }
    iIntros (p) "Hp L". rewrite /LR _at_sep. iDestruct "L" as "[TL L]".
    rewrite /= !interp_unfold /=. iModIntro. iFrame "Hp".
    (* [L] is unsettled *)
    rewrite /wp_unsettle_identity_all /wp_unsettle_identity ids_L unsettled_L.
    rewrite /L_pre _at_sep. iDestruct "TL" as "[TLs TLd]".
    iFrame "TLd". iIntros "UL".
    rewrite (_ : class_vbases source "L" = ["VB"%cpp_name]); last by vm_compute.
    cbn [vbases_identity]. iExists pvb. iFrame "VL".
    unfold vbase_settledR, vbase_unsettledR, vbase_ownR; rewrite ?ids_VB ?unsettled_VB.
    iSplitR; first done. iIntros "_". iModIntro.
    (* Take the virtual base back, and lend it to [R]. *)
    iDestruct (vbaseR_elim with "VL L") as "VB".
    iExists pvb. iFrame "V". iIntros "#VR !> BR". vb_step "VR". iApply "SR". iFrame "BR".
    iSplitL "VB". { iApply (vbaseR_intro with "VR VB"). }
    iIntros (p') "Hp' R". rewrite /RR _at_sep. iDestruct "R" as "[TR R]".
    iModIntro. iFrame "Hp'".
    rewrite /wp_unsettle_identity_all /wp_unsettle_identity ids_R unsettled_R.
    rewrite /R_pre _at_sep. iDestruct "TR" as "[TRs TRd]".
    iFrame "TRd". iIntros "UR".
    rewrite (_ : class_vbases source "R" = ["VB"%cpp_name]); last by vm_compute.
    cbn [vbases_identity]. iExists pvb. iFrame "VR".
    unfold vbase_settledR, vbase_unsettledR, vbase_ownR; rewrite ?ids_VB ?unsettled_VB.
    iSplitR; first done. iIntros "_". iModIntro.
    iDestruct (vbaseR_elim with "VR R") as "VB".
    (* the vtable pointer of [G] is installed after its bases: the whole
       object, its virtual base included, gets [G] as dynamic type *)
    rewrite /wp_init_identity_all /wp_init_identity unsettled_G ids_G.
    iFrame "UL UR". iIntros "(TGd & TLd & TRd)".
    rewrite (_ : class_vbases source "G" = ["VB"%cpp_name]); last by vm_compute.
    cbn [vbases_identity]. iExists pvb. iFrame "V".
    unfold vbase_settledR, vbase_unsettledR, vbase_ownR; rewrite ?ids_VB ?unsettled_VB.
    iSplitR; first done. iIntros "_".
    (* the field of [G] *)
    default_initialize_unfold. cbn.
    iIntros "Hg !>". rewrite interp_unfold /=. iModIntro.
    (* [structR] comes after the members *)
    iIntros "TGs".
    (* the body *)
    iApply wp_seq. rewrite wp_block_unfold. iIntros "!> !> !>". cbn.
    (* the virtual base gets its own identity back *)
    vb_step "V".
    iIntros "!> %p0 Hp0". iApply ("HQ" with "Hp0").
    rewrite /GR _at_sep. iSplitR "VB"; last by iApply (vbaseR_intro with "V VB").
    rewrite /G_pre /L_pre /R_pre !_at_sep !_at_offsetR. iFrame.
  Qed.

  (* The single specification of a destructor: it returns the virtual base. *)
  Definition dtor_type (cls : globname) : type :=
    Tmember_func (Tnamed cls) (Tfunction (FunctionType Tvoid nil)).
  Definition dtor_spec (cls : globname) (dnd : obj_name) (pre post : Rep) : mpred :=
    □ Forall (this : ptr) (Q : ptr -> epred),
      this |-> pre **
      (Forall p : ptr, p |-> primR Tvoid 1$m Vvoid -*
         this |-> nv_tblockR cls 1$m -* this |-> post -* Q p)
      -* wp_fptr (dtor_type cls) (_global dnd) [this] Q.

  Lemma G_dtor_ok (this : ptr) (Q : ptr -> epred) dtor :
    source.(symbols) !! "G::~G()"%cpp_name = Some (Odestructor dtor) ->
    dtor_spec "L" "L::~L()" (LR ["L"%cpp_name] 1$m) (vbaseR "L" "VB" (VBR 1$m)) **
    dtor_spec "R" "R::~R()" (RR ["R"%cpp_name] 1$m) (vbaseR "R" "VB" (VBR 1$m)) **
    this |-> GR ["G"%cpp_name] 1$m **
    (Forall p : ptr, p |-> primR Tvoid 1$m Vvoid -*
       this |-> nv_tblockR "G" 1$m -* this |-> vbaseR "G" "VB" (VBR 1$m) -* Q p)
    |-- wp_dtor source dtor [this] Q.
  Proof using Hσ.
    intros [= <-]. iIntros "(#SL & #SR & G & HQ)".
    rewrite /GR /G_pre /L_pre /R_pre !_at_sep !_at_offsetR.
    iDestruct "G" as "(((TLs & TLd) & (TRs & TRd) & TGs & TGd & Hg) & VB)".
    iDestruct (_at_vbaseR with "VB") as (pvb) "[#V VB]".
    iApply wp_dtor_intro. cbn.
    (* the virtual base is settled for [G] first *)
    vb_step "V".
    iModIntro.
    iFrame "TGs".
    rewrite /wpd_members /= !interp_unfold /=.
    (* the field of [G] *)
    rewrite (interp_unfold (FreeTemps.delete _ _ _)) /=.
    iApply destroy_val_intro_val; first done. cbn.
    iSplitL "Hg". { iExists Vundef. by rewrite uninitR_tptstoR. }
    rewrite interp_unfold /=. iModIntro.
    iModIntro.
    (* after the members, [G]'s token goes and its bases are unsettled *)
    rewrite /wp_revert_identity_all /wp_revert_identity ids_G unsettled_G.
    iFrame "TGd TLd TRd". iIntros "(UL & UR)".
    rewrite (_ : class_vbases source "G" = ["VB"%cpp_name]); last by vm_compute.
    cbn [vbases_identity]. iExists pvb. iFrame "V".
    unfold vbase_settledR, vbase_unsettledR, vbase_ownR; rewrite ?ids_VB ?unsettled_VB.
    iSplitR; first done. iIntros "_".
    (* [R], then [L]: each is settled, then borrows the virtual base of [G]. *)
    rewrite ?vbase_facts_down.unlock /=.
    iExists pvb. iFrame "V". iIntros "#VR".
    rewrite /wp_settle_identity_all /wp_settle_identity unsettled_R ids_R.
    iFrame "UR". iIntros "TRd".
    rewrite (_ : class_vbases source "R" = ["VB"%cpp_name]); last by vm_compute.
    cbn [vbases_identity]. iExists pvb. iFrame "VR".
    unfold vbase_settledR, vbase_unsettledR, vbase_ownR; rewrite ?ids_VB ?unsettled_VB.
    iSplitR; first done. iIntros "_".
    rewrite /wp_base_destructor /wp_mfptr.
    iApply "SR". iSplitL "VB TRs TRd".
    { rewrite /RR /R_pre !_at_sep. iFrame "TRs TRd". iApply (vbaseR_intro with "VR VB"). }
    iIntros (p) "Hp BR VB". iExists Vvoid. iFrame "Hp BR".
    iDestruct (vbaseR_elim with "VR VB") as "VB".
    (* the virtual base is unsettled after the return *)
    vb_step "VR". iModIntro.
    iExists pvb. iFrame "V". iIntros "#VL".
    rewrite /wp_settle_identity_all /wp_settle_identity unsettled_L ids_L.
    iFrame "UL". iIntros "TLd".
    rewrite (_ : class_vbases source "L" = ["VB"%cpp_name]); last by vm_compute.
    cbn [vbases_identity]. iExists pvb. iFrame "VL".
    unfold vbase_settledR, vbase_unsettledR, vbase_ownR; rewrite ?ids_VB ?unsettled_VB.
    iSplitR; first done. iIntros "_".
    iApply "SL". iSplitL "VB TLs TLd".
    { rewrite /LR /L_pre !_at_sep. iFrame "TLs TLd". iApply (vbaseR_intro with "VL VB"). }
    iIntros (p') "Hp' BL VB". iExists Vvoid. iFrame "Hp' BL".
    iDestruct (vbaseR_elim with "VL VB") as "VB".
    vb_step "VL". iModIntro.
    (* the virtual base gets its own identity back *)
    vb_step "V".
    iIntros "BG !> %p0 Hp0". iApply ("HQ" with "Hp0 BG").
    iApply (vbaseR_intro with "V VB").
  Qed.

  (** ** Complete objects *)

  Definition VB_ctor_spec : mpred :=
    □ Forall (this : ptr) (Q : ptr -> epred),
      this |-> tblockR (Tnamed "VB") 1$m **
      (Forall p : ptr, p |-> primR Tvoid 1$m Vvoid -* this |-> VBR 1$m -* Q p)
      -* wp_fptr (type_of_value (Oconstructor
            (Build_Ctor "VB" nil CC_C Ar_Definite exception_spec.MayThrow None)))
           (_global "VB::VB()") [this] Q.

  Lemma G_complete_ok ρ (g : ptr) (Q : FreeTemps -> epred) :
    VB_ctor_spec **
    ctor_spec "G" "G::G()" (vbaseR "G" "VB" (VBR 1$m)) (GR ["G"%cpp_name] 1$m) **
    (g |-> GR ["G"%cpp_name] 1$m ** g |-> completeR "G" 1$m -* Q FreeTemps.id)
    |-- wp_init source ρ (Tnamed "G") g (Econstructor "G::G()" [] (Tnamed "G")) Q.
  Proof using Hσ.
    iIntros "(#SVB & #SG & HQ)".
    iApply wp_init_constructor; first done.
    erewrite glob_def_genv_compat_vstruct; last by vm_compute.
    rewrite /wp_init_complete_vstruct ?wp_vbase_locations.unlock ?vbase_facts_down.unlock ?wp_base_ctor_call.unlock /ctor_fun_type /=.
    rewrite /wp_args /= /nd_seqs /= /wp.Mret.
    iIntros "!>" (pvbs Hlen) "F".
    destruct pvbs as [|pvb [|??]]; try done. cbn.
    repeat (case_bool_decide; try congruence).
    iDestruct "F" as "[[#V _] _]".
    rewrite wp_initialize_unqualified.unlock /=.
    (* 1. the virtual base, where the machine put it *)
    iApply wp_init_constructor; first done.
    erewrite glob_def_genv_compat_struct; last by vm_compute.
    rewrite /type_of_ctor /=.
    rewrite /wp_args /= /nd_seqs /= /wp.Mret.
    iIntros "!> BVB". iApply "SVB". iFrame "BVB".
    iIntros (p) "Hp VB".
    (* [VB] is unsettled until right before the call of [G]'s
       constructor, before the temporaries of its initializer are
       destroyed *)
    rewrite /= /wp_unsettle_identity_all /wp_unsettle_identity ids_VB unsettled_VB.
    rewrite (_ : class_vbases source "VB" = []); last by vm_compute.
    cbn [vbases_identity].
    rewrite !interp_unfold /=. iModIntro. iFrame "Hp".
    iSplitR; first done. iIntros "_". iModIntro.
    (* 2. the constructor, on the non-virtual part; the virtual base has
       its own identity at the call and at the return, then it is settled
       for [G] *)
    iIntros "BG". vb_step "V". iApply "SG". iFrame "BG".
    iSplitL "VB". { iApply (vbaseR_intro with "V VB"). }
    iIntros (p') "Hp' G". vb_step "V". iModIntro. iFrame "Hp'". iIntros "C".
    iApply "HQ". iFrame.
  Qed.

  Definition VB_dtor_spec : mpred :=
    □ Forall (this : ptr) (Q : ptr -> epred),
      this |-> VBR 1$m **
      (Forall p : ptr, p |-> primR Tvoid 1$m Vvoid -*
         this |-> tblockR (Tnamed "VB") 1$m -* Q p)
      -* wp_fptr (dtor_type "VB") (_global "VB::~VB()") [this] Q.

  (** Destroying a complete [G] also destroys its virtual base. It needs
      [completeR], which the construction of a complete [G] gives. *)
  Lemma G_destroy_ok (g : ptr) (Q : epred) :
    VB_dtor_spec **
    dtor_spec "G" "G::~G()" (GR ["G"%cpp_name] 1$m) (vbaseR "G" "VB" (VBR 1$m)) **
    g |-> GR ["G"%cpp_name] 1$m ** g |-> completeR "G" 1$m ** Q
    |-- wp_destroy_named source "G" g Q.
  Proof using Hσ.
    iIntros "(#SVB & #SG & G & C & Q)".
    rewrite {1}/GR _at_sep. iDestruct "G" as "[G VB]".
    iDestruct (_at_vbaseR with "VB") as (pvb) "[#V VB]".
    iApply wp_destroy_named_intro. cbn.
    rewrite /wp_destroy_vstruct ?wpd_vbases.unlock /wp_base_destructor /wp_mfptr /=.
    iModIntro. iFrame "C".
    (* the virtual base has its own identity at the call and at the
       return; then it is unsettled *)
    vb_step "V".
    iApply "SG". iSplitL "G VB".
    { rewrite /GR _at_sep. iFrame "G". iApply (vbaseR_intro with "V VB"). }
    iIntros (p) "Hp BG VB". iExists Vvoid. iFrame "Hp BG".
    iDestruct (vbaseR_elim with "V VB") as "VB".
    vb_step "V". iModIntro.
    iExists pvb. iFrame "V".
    (* [VB] is settled right before its destructor *)
    rewrite /wp_settle_identity_all /wp_settle_identity unsettled_VB ids_VB.
    rewrite (_ : class_vbases source "VB" = []); last by vm_compute.
    cbn [vbases_identity]. iSplitR; first done. iIntros "_".
    iApply wp_destructor_intro. rewrite /wp_mfptr /=.
    iApply "SVB". iFrame "VB".
    iIntros (p') "Hp' BVB". iExists Vvoid. iFrame.
  Qed.
End with_cpp.

(** ** What is not supported is stuck *)

cpp.prog stuck prog cpp:{{{
struct VB { int v; VB() {} };
// its constructor is only declared here
struct Decl : virtual VB { Decl(); };
// a virtual function in the hierarchy
struct PV { virtual void f() {} };
struct Poly : virtual PV { Poly() {} };
}}}.

(** Virtual functions in the hierarchy are supported: [Poly] is a class
    with virtual bases, whose constructor and destructor rules apply. *)
Example poly_vstruct :
  if stuck.(types) !! "Poly"%cpp_name is Some (Gvstruct _) then True else False := I.

(** Complete objects need a layout that [vstruct_layout_ok] accepts. *)
Definition layout_ok (tu : translation_unit) (cls : globname) : bool :=
  if tu.(types) !! cls is Some (Gvstruct vs) then vstruct_layout_ok tu cls vs else false.
Example diamond_layout_ok : layout_ok source "G" = true := eq_refl.

(** The layout check uses the target ABI for integer fields, including
    the underlying type of an enumeration. *)
Example layout_long_sizes :
  let sizes info :=
    let tu := makeTranslationUnit [] ∅ (<["E"%cpp_name := Genum Tlong [] None]> ∅)
                ∅ [] [] info ∅ ∅ ∅ ∅ [] in
    [tu_size_of tu Tlong; tu_size_of tu (Tenum "E")] in
  [sizes abi.arm32_linux; sizes abi.x64_linux] =
    [[Some 4%N; Some 4%N]; [Some 8%N; Some 8%N]].
Proof. vm_compute. reflexivity. Qed.

Section stuck.
  Context `{Σ : cpp_logic} {σ : genv}.

  (** A complete object cannot be constructed with a constructor that is
      only declared: its initializers for the virtual bases are unknown. *)
  Lemma decl_stuck ρ vs (p : ptr) (Q : FreeTemps -> epred) :
    stuck.(types) !! "Decl"%cpp_name = Some (Gvstruct vs) ->
    wp_init_complete_vstruct stuck ρ "Decl" vs QM p "Decl::Decl()" [] Q |-- False.
  Proof.
    intros [= <-]. rewrite /wp_init_complete_vstruct ?wp_vbase_locations.unlock ?vbase_facts_down.unlock ?wp_base_ctor_call.unlock /ctor_fun_type /=.
    apply UNSUPPORTED_elim.
  Qed.
End stuck.

(** ** Overlapping layouts

    The data of the pieces of a complete object (the virtual bases, then
    the non-virtual part) must be pairwise disjoint, but a piece may
    overlap the padding of another. The layouts below are clang's
    (x86-64). *)

cpp.prog overlap prog cpp:{{{
struct E {};
struct E2 {};
// [E] sits at offset 0, inside the non-virtual part.
struct Empty : virtual E { int x; Empty() {} };
// [E] and [E2] both sit at offset 0.
struct Two : virtual E, virtual E2 { int m; Two() {} };
struct V1 { long a; char c; V1() {} };
struct V2 { char d; };
// [V2] sits at offset 17, in the tail padding of [V1] (offsets 8 to 24).
struct Tail : virtual V1, virtual V2 { Tail() {} };
struct B { long a; char c; B() {} };
struct V { char v; };
// [V] sits at offset 18, in the tail padding of the base [B] (offsets 8
// to 24), whose storage is handed out after [V] is constructed: that
// storage does not cover [B]'s tail padding.
struct NvTail : B, virtual V { char g; NvTail() {} };
// [I] has no data but its vptr, which it shares with [Prim] at offset 0.
struct I { virtual ~I() {} };
struct Prim : virtual I { int x; Prim() {} };
struct X5 { char x; };
// The data of the non-virtual part of [W] is its vptr and [w]: offsets
// 0 to 9.
struct W : virtual X5 { char w; W() {} };
struct V3 { char d; };
// [W] at offset 8, [X5] at 17, [V3] at 18.
struct Outer : virtual W, virtual V3 { Outer() {} };
}}}.

Example empty_ok : layout_ok overlap "Empty" = true := eq_refl.
Example two_ok : layout_ok overlap "Two" = true := eq_refl.
Example tail_ok : layout_ok overlap "Tail" = true := eq_refl.
Example nv_tail_ok : layout_ok overlap "NvTail" = true := eq_refl.
Example prim_no : layout_ok overlap "Prim" = false := eq_refl.

(** Layout metadata is untrusted: a complete object whose alignment is
    not valid for its size is rejected (its [align_of] would be unknown,
    while its pieces claim alignment). *)
Example bad_alignment_no :
  if overlap.(types) !! "Empty"%cpp_name is Some (Gvstruct vs) then
    vstruct_layout_ok overlap "Empty"
      {| vs_struct := {| s_bases := vs.(vs_struct).(s_bases); s_fields := vs.(vs_struct).(s_fields);
                         s_virtuals := vs.(vs_struct).(s_virtuals); s_overrides := vs.(vs_struct).(s_overrides);
                         s_dtor := vs.(vs_struct).(s_dtor);
                         s_trivially_destructible := vs.(vs_struct).(s_trivially_destructible);
                         s_pass_by_temporary := vs.(vs_struct).(s_pass_by_temporary);
                         s_delete := vs.(vs_struct).(s_delete); s_layout := vs.(vs_struct).(s_layout);
                         s_size := vs.(vs_struct).(s_size); s_alignment := 0;
                         s_nonpublic_bases := vs.(vs_struct).(s_nonpublic_bases) |};
         vs_vbases := vs.(vs_vbases); vs_nv_alignment := vs.(vs_nv_alignment);
         vs_nonpublic_vbases := vs.(vs_nonpublic_vbases);
         vs_mixed_access_vbases := vs.(vs_mixed_access_vbases) |} = false
  else False := eq_refl.

Definition vs_with (vs : VStruct) (vbases : list (classname * LayoutInfo)) : VStruct :=
  {| vs_struct := vs.(vs_struct); vs_vbases := vbases;
     vs_nv_alignment := vs.(vs_nv_alignment); vs_nonpublic_vbases := vs.(vs_nonpublic_vbases);
     vs_mixed_access_vbases := vs.(vs_mixed_access_vbases) |}.

(** A virtual base without virtual bases needs room for its whole size,
    which its [type_ptr] covers once it is constructed, even when it has
    no data: [E] cannot sit at the end of [Empty]. *)
Example empty_at_end_no :
  match overlap.(types) !! "Empty"%cpp_name with
  | Some (Gvstruct e) =>
    vstruct_layout_ok overlap "Empty"
      (vs_with e [("E"%cpp_name, {| li_offset := 8 * Z.of_N e.(vs_struct).(s_size) |})]) = false
  | _ => False
  end.
Proof. vm_compute. reflexivity. Qed.

(** A piece may start right after the data of another, but not inside it:
    with [V3] moved from offset 18 to 17 ([X5] moving to 18), [V3] still
    avoids [W]'s data (offsets 8 to 17 of [Outer]); at offset 16 it would
    overlap [w]. *)
Example outer_data_boundary :
  match overlap.(types) !! "Outer"%cpp_name with
  | Some (Gvstruct o) =>
    let edit x5 v3 := vs_with o [("X5"%cpp_name, {| li_offset := x5 |});
                                 ("W"%cpp_name, {| li_offset := 64 |});
                                 ("V3"%cpp_name, {| li_offset := v3 |})] in
    [vstruct_layout_ok overlap "Outer" o;
     vstruct_layout_ok overlap "Outer" (edit 144 136);
     vstruct_layout_ok overlap "Outer" (edit 144 128)] = [true; true; false]
  | _ => False
  end.
Proof. vm_compute. reflexivity. Qed.

(** ** Misaligned bases

    The rules assume every pointer to a [C] is aligned to [alignof(C)],
    also at a base subobject, so every base must sit at an offset aligned
    to its class's full alignment. clang puts [C] at offset 8 in [D]
    below, while [alignof(C)] is 16 (see [agent-docs/alignof.md]); cpp2v
    rejects [D], and so must the layout check, for a translation unit
    built by hand with clang's layout. *)

cpp.prog misaligned prog cpp:{{{
struct alignas(16) V { char v; };
struct C : virtual V { };
struct P : virtual V { };
struct D : P, C { };
}}}.

(** [D] with [C] at [c] bits, [V] at [v] bits, and [size] bytes. *)
Definition misaligned_D (c v : Z) (size : N) : VStruct := {|
  vs_struct := {|
    s_bases := [("P"%cpp_name, {| li_offset := 0 |}); ("C"%cpp_name, {| li_offset := c |})];
    s_fields := []; s_virtuals := []; s_overrides := [];
    s_dtor := "D::~D()"; s_trivially_destructible := true; s_pass_by_temporary := None; s_delete := None;
    s_layout := Unspecified; s_size := size; s_alignment := 16;
    s_nonpublic_bases := [] |};
  vs_vbases := [("V"%cpp_name, {| li_offset := v |})];
  vs_nv_alignment := 8;
  vs_nonpublic_vbases := [];
  vs_mixed_access_vbases := [] |}.

Definition with_D (vs : VStruct) : translation_unit :=
  makeTranslationUnit misaligned.(symbol_links) misaligned.(symbols) (<["D"%cpp_name := Gvstruct vs]> misaligned.(types))
    misaligned.(namespace_aliases) misaligned.(initializer) misaligned.(asserts) misaligned.(abi)
    misaligned.(msymbols) misaligned.(mtypes) misaligned.(maliases) misaligned.(minstances)
    misaligned.(dropped_symbols).

(** clang's layout ([C] at 8, [V] at 16) is rejected; with [C] at 16
    ([V] at 32), the same hierarchy is accepted. *)
Example misaligned_base_no :
  let check c v size := vstruct_layout_ok (with_D (misaligned_D c v size)) "D" (misaligned_D c v size) in
  [check 64 128 32%N; check 128 256 48%N] = [false; true].
Proof. vm_compute. reflexivity. Qed.

(** ** Bases extending past the object

    A base with virtual bases may own fewer than [sizeof] bytes: below,
    clang puts [C] (24 bytes, with its empty virtual base [E]) at offset 16
    of the 32-byte [D], and places [E] at offset 0 of [D]. So the
    past-the-end pointer of [C] in [d] is at [d + 40], outside [d]. Such
    layouts are supported: past-the-end validity follows the pointer's
    path, not the allocation ([type_ptr_valid_plus_one]; SkyLabsAI/BRiCk#572).
    cpp2v accepts [D], and so does the layout check. *)

cpp.prog extent prog cpp:{{{
struct E {};
struct F {};
struct X : E {};
struct C : X, virtual E { long c; };
struct P : virtual F { long p; };
struct D : P, C {};
}}}.

Example extent_D_layout_ok : layout_ok extent "D" = true.
Proof. vm_compute. reflexivity. Qed.

(** [D] with [s_size] [size]: clang's 32 bytes, or 40. *)
Definition extent_D (size : N) : VStruct := {|
  vs_struct := {|
    s_bases := [("P"%cpp_name, {| li_offset := 0 |}); ("C"%cpp_name, {| li_offset := 128 |})];
    s_fields := []; s_virtuals := []; s_overrides := [];
    s_dtor := "D::~D()"; s_trivially_destructible := true; s_pass_by_temporary := None; s_delete := None;
    s_layout := Unspecified; s_size := size; s_alignment := 8;
    s_nonpublic_bases := [] |};
  vs_vbases := [("F"%cpp_name, {| li_offset := 0 |}); ("E"%cpp_name, {| li_offset := 0 |})];
  vs_nv_alignment := 8;
  vs_nonpublic_vbases := [];
  vs_mixed_access_vbases := [] |}.

Definition extent_with_D (vs : VStruct) : translation_unit :=
  makeTranslationUnit extent.(symbol_links) extent.(symbols) (<["D"%cpp_name := Gvstruct vs]> extent.(types))
    extent.(namespace_aliases) extent.(initializer) extent.(asserts) extent.(abi)
    extent.(msymbols) extent.(mtypes) extent.(maliases) extent.(minstances)
    extent.(dropped_symbols).

Example extent_base_no :
  let check size := vstruct_layout_ok (extent_with_D (extent_D size)) "D" (extent_D size) in
  [check 32%N; check 40%N] = [true; true].
Proof. vm_compute. reflexivity. Qed.

Section overlap.
  Context `{Σ : cpp_logic} {σ : genv}.
  Hypothesis Hσ : overlap ⊧ σ.

  (** An empty virtual base sits at offset 0, inside the storage of the
      non-virtual part: a complete [Empty] can still be constructed and
      destroyed, because [E] has no data. *)
  Definition ER (q : cQp.t) : Rep := structR "E" q.
  Definition EmptyR (path : list globname) (q : cQp.t) : Rep :=
    structR "Empty" q ** derivationR "Empty" path q **
    _field "Empty::x" |-> uninitR Tint q ** vbaseR "Empty" "E" (ER q).

  (** The identity tokens of [E], which has no vtable. *)
  Lemma overlap_fuel_ge : 1 <= NM.cardinal (types (genv_tu σ)).
  Proof using Hσ.
    etrans; last by apply type_table_le_cardinal, types_compat, genv_compat_submodule, Hσ.
    vm_compute. lia.
  Qed.

  Lemma ids_E (p : ptr) path q :
    p |-> derivationsR overlap true "E" path q -|- emp.
  Proof using Hσ.
    rewrite /derivationsR. move: overlap_fuel_ge.
    case: (NM.cardinal _) => [|f] ?; [lia|]. cbn. by rewrite right_id _at_emp.
  Qed.
  Lemma unsettled_E (p : ptr) q :
    p |-> unsettledR overlap true "E" q -|- emp.
  Proof using Hσ.
    rewrite /unsettledR. move: overlap_fuel_ge.
    case: (NM.cardinal _) => [|f] ?; [lia|]. cbn. by rewrite right_id _at_emp.
  Qed.

  (** One step of a virtual-base identity transition: [E] has no token. *)
  Ltac vb_step V :=
    unfold wp_unsettle_vbases, wp_resettle_vbases, wp_enter_vbases, wp_leave_vbases;
    cbn [vbases_identity List.map fst vs_vbases];
    iExists _; iFrame V;
    unfold vbase_settledR, vbase_unsettledR, vbase_ownR; rewrite ?ids_E ?unsettled_E;
    iSplitR; [done|]; iIntros "_".

  Definition E_ctor_spec : mpred :=
    □ Forall (this : ptr) (Q : ptr -> epred),
      this |-> tblockR (Tnamed "E") 1$m **
      (Forall p : ptr, p |-> primR Tvoid 1$m Vvoid -* this |-> ER 1$m -* Q p)
      -* wp_fptr (type_of_value (Oconstructor
            (Build_Ctor "E" nil CC_C Ar_Definite exception_spec.NoThrow None)))
           (_global "E::E()") [this] Q.

  Lemma Empty_complete_ok ρ (e : ptr) (Q : FreeTemps -> epred) :
    E_ctor_spec **
    ctor_spec "Empty" "Empty::Empty()" (vbaseR "Empty" "E" (ER 1$m)) (EmptyR ["Empty"%cpp_name] 1$m) **
    (e |-> EmptyR ["Empty"%cpp_name] 1$m ** e |-> completeR "Empty" 1$m -* Q FreeTemps.id)
    |-- wp_init overlap ρ (Tnamed "Empty") e (Econstructor "Empty::Empty()" [] (Tnamed "Empty")) Q.
  Proof using Hσ.
    iIntros "(#SE & #SEm & HQ)".
    iApply wp_init_constructor; first done.
    erewrite glob_def_genv_compat_vstruct; last by vm_compute.
    rewrite /wp_init_complete_vstruct ?wp_vbase_locations.unlock ?vbase_facts_down.unlock ?wp_base_ctor_call.unlock /ctor_fun_type /=.
    rewrite /wp_args /= /nd_seqs /= /wp.Mret.
    iIntros "!>" (pvbs Hlen) "F".
    destruct pvbs as [|pvb [|??]]; try done. cbn.
    repeat (case_bool_decide; try congruence).
    iDestruct "F" as "[[#V _] _]".
    rewrite wp_initialize_unqualified.unlock /=.
    (* 1. the empty virtual base, at the start of the object *)
    iApply wp_init_constructor; first done.
    erewrite glob_def_genv_compat_struct; last by vm_compute.
    rewrite /type_of_ctor /=.
    rewrite /wp_args /= /nd_seqs /= /wp.Mret.
    iIntros "!> BE". iApply "SE". iFrame "BE".
    iIntros (p) "Hp E".
    (* [E] is unsettled until right before the call of [Empty]'s
       constructor, before the temporaries of its initializer are
       destroyed *)
    rewrite /= /wp_unsettle_identity_all /wp_unsettle_identity ids_E unsettled_E.
    rewrite (_ : class_vbases overlap "E" = []); last by vm_compute.
    cbn [vbases_identity].
    rewrite !interp_unfold /=. iModIntro. iFrame "Hp".
    iSplitR; first done. iIntros "_". iModIntro.
    (* 2. the constructor, on the non-virtual part, which overlaps [E] *)
    iIntros "BEm". vb_step "V". iApply "SEm". iFrame "BEm".
    iSplitL "E". { iApply (vbaseR_intro with "V E"). }
    iIntros (p') "Hp' Em". vb_step "V". iModIntro. iFrame "Hp'". iIntros "C".
    iApply "HQ". iFrame.
  Qed.

  Definition E_dtor_spec : mpred :=
    □ Forall (this : ptr) (Q : ptr -> epred),
      this |-> ER 1$m **
      (Forall p : ptr, p |-> primR Tvoid 1$m Vvoid -*
         this |-> tblockR (Tnamed "E") 1$m -* Q p)
      -* wp_fptr (dtor_type "E") (_global "E::~E()") [this] Q.

  Lemma Empty_destroy_ok (e : ptr) (Q : epred) :
    E_dtor_spec **
    dtor_spec "Empty" "Empty::~Empty()" (EmptyR ["Empty"%cpp_name] 1$m) (vbaseR "Empty" "E" (ER 1$m)) **
    e |-> EmptyR ["Empty"%cpp_name] 1$m ** e |-> completeR "Empty" 1$m ** Q
    |-- wp_destroy_named overlap "Empty" e Q.
  Proof using Hσ.
    iIntros "(#SE & #SEm & Em & C & Q)".
    rewrite {1}/EmptyR !_at_sep. iDestruct "Em" as "(Ems & Emd & Emx & E)".
    iDestruct (_at_vbaseR with "E") as (pvb) "[#V E]".
    iApply wp_destroy_named_intro. cbn.
    rewrite /wp_destroy_vstruct ?wpd_vbases.unlock /wp_base_destructor /wp_mfptr /=.
    iModIntro. iFrame "C".
    vb_step "V".
    iApply "SEm". iSplitL "Ems Emd Emx E".
    { rewrite /EmptyR !_at_sep. iFrame "Ems Emd Emx". iApply (vbaseR_intro with "V E"). }
    iIntros (p) "Hp BEm E". iExists Vvoid. iFrame "Hp BEm".
    iDestruct (vbaseR_elim with "V E") as "E".
    vb_step "V". iModIntro.
    iExists pvb. iFrame "V".
    (* [E] is settled right before its destructor *)
    rewrite /wp_settle_identity_all /wp_settle_identity unsettled_E ids_E.
    rewrite (_ : class_vbases overlap "E" = []); last by vm_compute.
    cbn [vbases_identity]. iSplitR; first done. iIntros "_".
    iApply wp_destructor_intro. rewrite /wp_mfptr /=.
    iApply "SE". iFrame "E".
    iIntros (p') "Hp' BE". iExists Vvoid. iFrame.
  Qed.
End overlap.
