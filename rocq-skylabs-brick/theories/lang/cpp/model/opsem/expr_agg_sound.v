(*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)

(** * Soundness of the rules for array subscripts and member access

Each lemma of this file has the statement of an axiom of [logic/expr.v]
([RULE]). The proof uses the model of the weakest preconditions
([WpModel]).

The machine computes the address of an array element or of a member without
an access to the object. In C++, an invalid address is undefined behavior
also without an access. Thus, the machine has no step if the address is not
a valid reference in the memory ([mem_ref]). The rules give [reference_to]
for the address, and the law [mem_interp_ref] gives [mem_ref] from it. *)

Require Import skylabs.iris.extra.proofmode.proofmode.

Require Import skylabs.lang.cpp.logic.
Require Import skylabs.lang.cpp.model.opsem.sound_base.

Module Type expr_agg_sound_F (Import Mem : OPSEM_MEM) (Import Env : OPSEM_ENV Mem).
Import Env.WPE Env.const Env.builtins Env.cptr Env.destroy Env.initializers Env.call Env.func Env.atomics Env.E Env.S Env.E__newdelete Env.E__bitfield.

#[local] Set Printing Coercions.

Lemma agg_language_version_sub tu tu' :
  sub_module tu tu' -> language_version tu' = language_version tu.
Proof. move=> Hsub. by rewrite /language_version (abi_compat _ _ Hsub). Qed.

(** A machine value that represents a pointer is that pointer. *)
Lemma agg_val_related_ptr {σ : genv} ty p w :
  val_related ty (Vptr p) w -> w = Vptr p.
Proof. move=> /val_related_Vptr. done. Qed.

(** A machine value represents at most one integer. *)
Lemma val_related_Vint_det {σ : genv} ty z1 z2 w :
  val_related ty (Vint z1) w -> val_related ty (Vint z2) w -> z1 = z2.
Proof.
  move=> H1 H2. apply: (val_related_Vint ty). etrans; first exact: H1. by symmetry.
Qed.

Section with_cpp.
  Context {thread_info : biIndex} {Σ : gFunctors} {CL : cpp_logic thread_info Σ}.
  Context {σ : genv}.

  (** The statement of the axiom [ax] of BRiCk. *)
  #[local] Notation RULE ax :=
    ltac:(let T := type of (ax thread_info Σ CL σ) in exact T) (only parsing).

  (** ** Helpers *)

  (** A step that needs a valid reference ([mem_ref]). *)
  Lemma mwp_mem_ref c P c0 ty p Φ :
    plan σ c = Amem P ->
    (forall m, mem_ref σ m ty p -> P m c0 /\ forall c', P m c' -> c' = c0) ->
    reference_to ty p ⊢ ▷ WPm c0 Φ -∗ WPm c Φ.
  Proof.
    iIntros (Hp HP) "#R H". iApply mwp_mem; first exact: Hp.
    iSplit; last done.
    iIntros (m) "Hm". iDestruct (mem_interp_ref with "Hm R") as %Hr.
    iPureIntro. exact: HP.
  Qed.

  (** The base of a subscript ([wp_ptr]). *)
  Definition ptr_post (p : ptr) (r : res) : mpred := [| res_ptr r = Some p |].

  Lemma mrun_ptr tu tu' ρ vc e :
    sub_module tu tu' ->
    mrun (denoteModule tu') (Feval (vcat_of vc) tu' ρ e) ptr_post (wp_ptr tu ρ vc e).
  Proof.
    move=> Hsub Q K Φ. iIntros "#M H HK". destruct vc; rewrite /wp_ptr /=.
    - rewrite wp_lval_unseal. iApply ("H" $! tu' with "[//] M").
      iIntros (p free) "_ Q". by iApply ("HK" $! p (Rloc p free) with "[] Q").
    - rewrite wp_operand_unseal. iApply ("H" $! tu' with "[//] M").
      iIntros (v free) "_ H". iIntros (w Hw). iDestruct "H" as (p) "[-> Q]".
      rewrite (agg_val_related_ptr _ _ _ Hw).
      by iApply ("HK" $! p (Rval (Vptr p) free) with "[] Q").
    - rewrite wp_xval_unseal. iApply ("H" $! tu' with "[//] M").
      iIntros (p free) "_ Q". by iApply ("HK" $! p (Rloc p free) with "[] Q").
  Qed.

  (** The index of a subscript ([wp_int]). *)
  Definition int_post (ty : type) (z : Z) (r : res) : mpred :=
    ∃ w free, [| r = Rval w free /\ val_related ty (Vint z) w |].

  Lemma mrun_int tu tu' ρ e :
    sub_module tu tu' ->
    mrun (denoteModule tu') (Feval VCo tu' ρ e) (int_post (type_of e)) (wp_int tu ρ e).
  Proof.
    move=> Hsub Q K Φ. iIntros "#M H HK". rewrite /wp_int wp_operand_unseal.
    iApply ("H" $! tu' with "[//] M"). iIntros (v free) "_ H". iIntros (w Hw).
    iDestruct "H" as (z) "[-> Q]".
    iApply ("HK" $! z (Rval w free) with "[] Q"). iPureIntro. by exists w, free.
  Qed.

  (** The xvalue base of [wp_xval_subscript]. *)
  Lemma mrun_xptr tu tu' ρ e :
    sub_module tu tu' ->
    mrun (denoteModule tu') (Feval VCx tu' ρ e) ptr_post (wp_xval_m tu ρ e).
  Proof.
    move=> Hsub Q K Φ. iIntros "#M H HK".
    iApply ("H" $! tu' with "[//] M").
    iIntros (p free) "_ Q". by iApply ("HK" $! p (Rloc p free) with "[] Q").
  Qed.

  (** The step that computes the address of the element. *)
  Lemma plan_subscript_sound c e ity t rb ri p idx free K Φ (Q : ptr -> FreeTemps -> epred) :
    ty_eq (type_of e) t ->
    plan σ c = plan_subscript σ ity t rb ri free K ->
    ptr_post p rb -∗ int_post ity idx ri -∗
    (reference_to t (p .[ erase_qualifiers t ! idx ]) **
       Q (p .[ erase_qualifiers t ! idx ]) free) -∗
    (∀ p free, reference_to (type_of e) p -∗ Q p free -∗ WPm (Fret (Rloc p free), K) Φ) -∗
    WPm c Φ.
  Proof.
    iIntros (Hty Hp) "%Hb Hi [#R Q] HK". iDestruct "Hi" as (w f2) "[-> %Hw]".
    iApply (mwp_mem_ref with "R").
    { by rewrite Hp /plan_subscript Hb. }
    { move=> m Hm. split; first by exists idx.
      move=> c' [z [Hz [_ ->]]]. by rewrite (val_related_Vint_det _ _ _ _ Hz Hw). }
    iIntros "!>". iApply ("HK" with "[] Q").
    iApply (reference_to_ty_eq t); last done. exact: ty_eq_sym.
  Qed.

  (** ** Array subscripts *)

  Lemma wp_lval_subscript : RULE (@E_rules.wp_lval_subscript).
  Proof.
    intros tu ρ e side vc i t Q Hsch. rewrite wp_lval_unseal /wp_lval_m.
    iIntros "H" (tu' Hsub) "#M". iIntros (K Φ) "HK".
    destruct (static_ok VCl (Esubscript e i t)) eqn:Hok;
      last by iApply mwp_loop; rewrite /= Hok.
    have Hty : ty_eq (type_of (Esubscript e i t)) t by apply Is_true_true.
    destruct side.
    - iApply (eval2_sound with "M H"); [exact: mrun_ptr|exact: mrun_int| |].
      { by rewrite /= Hok /plan_esubscript Hsch /= (agg_language_version_sub _ _ Hsub). }
      iIntros (base idx r1 r2 free) "Hb Hi H".
      iApply (plan_subscript_sound with "Hb Hi H HK"); first done. done.
    - iApply (eval2_sound with "M H"); [exact: mrun_int|exact: mrun_ptr| |].
      { by rewrite /= Hok /plan_esubscript Hsch /= (agg_language_version_sub _ _ Hsub). }
      iIntros (idx base r1 r2 free) "Hi Hb H".
      iApply (plan_subscript_sound with "Hb Hi H HK"); first done. done.
  Qed.

  Lemma wp_xval_subscript : RULE (@E_rules.wp_xval_subscript).
  Proof.
    intros tu ρ e side i t Q Hsch. rewrite wp_xval_unseal /wp_xval_m.
    iIntros "H" (tu' Hsub) "#M". iIntros (K Φ) "HK".
    destruct (static_ok VCx (Esubscript e i t)) eqn:Hok;
      last by iApply mwp_loop; rewrite /= Hok.
    have Hty : ty_eq (type_of (Esubscript e i t)) t by apply Is_true_true.
    destruct side.
    - iApply (eval2_sound with "M H"); [exact: mrun_xptr|exact: mrun_int| |].
      { by rewrite /= Hok /plan_esubscript Hsch /= (agg_language_version_sub _ _ Hsub). }
      iIntros (base idx r1 r2 free) "Hb Hi H".
      iApply (plan_subscript_sound with "Hb Hi H HK"); first done. done.
    - iApply (eval2_sound with "M H"); [exact: mrun_int|exact: mrun_xptr| |].
      { by rewrite /= Hok /plan_esubscript Hsch /= (agg_language_version_sub _ _ Hsub). }
      iIntros (idx base r1 r2 free) "Hi Hb H".
      iApply (plan_subscript_sound with "Hb Hi H HK"); first done. done.
  Qed.

  (** ** Member access *)

  (** [read_decl] for a member of reference type: the machine loads the
      reference. *)
  Lemma read_decl_ref_free_sound c e rty p free (Q : ptr -> FreeTemps -> epred) K Φ :
    ty_eq (type_of e) rty ->
    plan σ c = Aload (Tref (erase_qualifiers rty)) p (fun w =>
      match w with Vptr r => (Fret (Rloc r free), K) | _ => (Floop, K) end) ->
    (Exists r, (Exists q, p |-> primR (Tref (erase_qualifiers rty)) q (Vref r) ** True)
       //\\ Q r free) ⊢
    (∀ p free, reference_to (type_of e) p -∗ Q p free -∗ WPm (Fret (Rloc p free), K) Φ) -∗
    WPm c Φ.
  Proof.
    move=> Hty Hplan. iIntros "H HK". iDestruct "H" as (r) "H".
    iApply (mwp_load _ _ _ _ (Vref r)); first exact: Hplan.
    iSplit.
    - iDestruct "H" as "[H _]". iDestruct "H" as (q) "[H _]".
      iDestruct (primR_tptstoR_acc with "H") as (v') "(% & H & _)".
      iExists q, v'. by iFrame.
    - iAssert (reference_to (erase_qualifiers rty) r) as "#R".
      { iDestruct "H" as "[H _]". iDestruct "H" as (q) "[H _]".
        iDestruct (observe (has_type (Vref r) (Tref (erase_qualifiers rty))) with "H")
          as "#T".
        by iApply has_type_ref'. }
      iDestruct "H" as "[_ Q]". iIntros "!>" (w Hw).
      rewrite (agg_val_related_ptr _ _ _ Hw).
      iApply ("HK" with "[] Q").
      iApply (reference_to_ty_eq _ (erase_qualifiers rty)); last done.
      exact: ty_eq_trans (ty_eq_erase_r _).
  Qed.

  (** [read_decl] for a member of an object type: the machine checks that
      the address is a valid reference. *)
  Lemma read_decl_obj_mem_sound c e ty p free (Q : ptr -> FreeTemps -> epred) K Φ :
    ty_eq (type_of e) ty ->
    plan σ c = Amem (fun mm c' => mem_ref σ mm (erase_qualifiers ty) p /\
                                  c' = (Fret (Rloc p free), K)) ->
    reference_to (erase_qualifiers ty) p ** Q p free ⊢
    (∀ p free, reference_to (type_of e) p -∗ Q p free -∗ WPm (Fret (Rloc p free), K) Φ) -∗
    WPm c Φ.
  Proof.
    move=> Hty Hplan. iIntros "[#R Q] HK".
    iApply (mwp_mem_ref with "R"); first exact: Hplan.
    { move=> m Hm. split; first done. by move=> c' [_ ->]. }
    iIntros "!>". iApply ("HK" with "[] Q").
    iApply (reference_to_ty_eq _ (erase_qualifiers ty)); last done.
    exact: ty_eq_trans (ty_eq_erase_r _).
  Qed.

  (** The guard of [static_ok] for a member access. *)
  Definition member_ty_ok (e : Expr) (ty : type) : bool :=
    match drop_qualifiers ty with
    | Tref rty | Trv_ref rty => ty_eq (type_of e) rty
    | _ => ty_eq (type_of e) ty
    end.

  Lemma plan_member_sound c e nm m ty p free (Q : ptr -> FreeTemps -> epred) K Φ :
    member_ty_ok e ty ->
    plan σ c = plan_member σ nm m ty p free K ->
    read_decl (p ,, _field (Field nm m)) ty (fun p' => Q p' free) ⊢
    (∀ p free, reference_to (type_of e) p -∗ Q p free -∗ WPm (Fret (Rloc p free), K) Φ) -∗
    WPm c Φ.
  Proof.
    rewrite /member_ty_ok /read_decl. move=> Hty Hplan. move: Hplan.
    rewrite /plan_member.
    destruct (drop_qualifiers ty) eqn:Hd => Hplan; iIntros "H HK".
    all: try by iApply (read_decl_ref_free_sound _ e _ _ free Q _ _ Hty Hplan with "H HK").
    all: by iApply (read_decl_obj_mem_sound _ e ty _ free Q _ _ Hty Hplan with "H HK").
  Qed.

  Lemma wp_lval_member : RULE (@E_rules.wp_lval_member).
  Proof.
    intros tu ρ arrow ty a m mut vc cv nm Q Hagg. rewrite wp_lval_unseal.
    iIntros "H" (tu' Hsub) "#M". iIntros (K Φ) "HK".
    destruct (static_ok VCl (Emember arrow a m mut ty)) eqn:Hok;
      last by iApply mwp_loop; rewrite /= Hok.
    have Hty : member_ty_ok (Emember arrow a m mut ty) ty by apply Is_true_true.
    rewrite /read_arrow. destruct arrow.
    - destruct (unptr (drop_qualifiers (type_of a))) as [t|] eqn:Ht;
        last by iDestruct "H" as "[]".
      iApply mwp_tau; first by rewrite /= Hok /plan_emember Hagg /plan_arrow Ht. iNext.
      rewrite wp_operand_unseal. iApply ("H" $! tu' with "[//] M").
      iIntros (v free) "_ H". iIntros (w Hw).
      destruct v; try by iDestruct "H" as "[]".
      rewrite (agg_val_related_ptr _ _ _ Hw). iDestruct "H" as "[_ H]".
      by iApply (plan_member_sound with "H HK").
    - rewrite /wp_glval. destruct (valcat_of a) eqn:Hvc.
      2: by iApply mwp_loop; rewrite /= Hok /plan_emember Hagg /plan_arrow /glval_cat Hvc.
      all: iApply mwp_tau; first by rewrite /= Hok /plan_emember Hagg /plan_arrow /glval_cat Hvc.
      all: iNext; rewrite ?wp_lval_unseal ?wp_xval_unseal.
      all: iApply ("H" $! tu' with "[//] M"); iIntros (p free) "_ H".
      all: by iApply (plan_member_sound with "H HK").
  Qed.

  Lemma wp_xval_member : RULE (@E_rules.wp_xval_member).
  Proof.
    intros tu ρ ty a m mut cv nm Q Hagg. rewrite wp_xval_unseal.
    iIntros "H" (tu' Hsub) "#M". iIntros (K Φ) "HK".
    destruct (static_ok VCx (Emember false a m mut ty)) eqn:Hok;
      last by iApply mwp_loop; rewrite /= Hok.
    have Hty : member_ty_ok (Emember false a m mut ty) ty by apply Is_true_true.
    destruct (decltype.to_valcat ty) eqn:Hvc; try by iDestruct "H" as "[]".
    iApply mwp_tau.
    { by rewrite /= Hok /plan_emember Hagg Hvc. }
    iNext. iApply ("H" $! tu' with "[//] M"). iIntros (p free) "_ H".
    by iApply (plan_member_sound with "H HK").
  Qed.

  (** ** Members that ignore the object ([Emember_ignore]) *)

  (** The evaluation of the object ([read_arrow]), then the frame
      [KFignore]. *)
  Lemma ignore_obj_sound c tu tu' ρ vc arrow obj e (R : FreeTemps -> epred) K Φ :
    sub_module tu tu' ->
    plan σ c = plan_ignore vc tu' ρ arrow obj e K ->
    denoteModule tu' ⊢
    wp_ignore_obj tu ρ arrow obj R -∗
    (∀ free1, R free1 -∗ WPm (Feval vc tu' ρ e, KFaddfree free1 :: K) Φ) -∗
    WPm c Φ.
  Proof.
    move=> Hsub Hp. iIntros "#M H HK". rewrite /wp_ignore_obj /read_arrow.
    move: Hp. rewrite /plan_ignore /plan_arrow. destruct arrow => Hp.
    - destruct (unptr (drop_qualifiers (type_of obj))) as [t|] eqn:Ht;
        last by iDestruct "H" as "[]".
      iApply mwp_tau; first exact: Hp. iNext.
      rewrite wp_operand_unseal. iApply ("H" $! tu' with "[//] M").
      iIntros (v free) "_ H". iIntros (w Hw).
      destruct v; try by iDestruct "H" as "[]".
      rewrite (agg_val_related_ptr _ _ _ Hw). iDestruct "H" as "[#R H]".
      iApply (mwp_mem_ref with "R"); first reflexivity.
      { move=> mm Hm. split; first done. by move=> c' [_ ->]. }
      iIntros "!>". by iApply "HK".
    - rewrite /wp_glval. move: Hp. rewrite /glval_cat.
      destruct (valcat_of obj) eqn:Hvc => Hp.
      2: by iApply mwp_loop.
      all: iApply mwp_tau; first exact: Hp.
      all: iNext; rewrite ?wp_lval_unseal ?wp_xval_unseal.
      all: iApply ("H" $! tu' with "[//] M"); iIntros (p free) "_ H".
      all: wp_tau; by iApply "HK".
  Qed.

  Lemma wp_operand_member_ignore : RULE (@E_rules.wp_operand_member_ignore).
  Proof.
    intros tu ρ arrow obj e Q. rewrite wp_operand_unseal.
    iIntros "H" (tu' Hsub) "#M". iIntros (K Φ) "HK".
    iApply (ignore_obj_sound with "M H"); [done|reflexivity|].
    iIntros (free1) "H". iApply ("H" $! tu' with "[//] M").
    iIntros (v free2) "T Q". iIntros (w Hw). wp_tau. by iApply ("HK" with "T Q").
  Qed.

  Lemma wp_lval_member_ignore : RULE (@E_rules.wp_lval_member_ignore).
  Proof.
    intros tu ρ arrow obj e Q. rewrite wp_lval_unseal.
    iIntros "H" (tu' Hsub) "#M". iIntros (K Φ) "HK".
    iApply (ignore_obj_sound with "M H"); [done|reflexivity|].
    iIntros (free1) "H". iApply ("H" $! tu' with "[//] M").
    iIntros (p free2) "T Q". wp_tau. by iApply ("HK" with "T Q").
  Qed.

  Lemma wp_xval_member_ignore : RULE (@E_rules.wp_xval_member_ignore).
  Proof.
    intros tu ρ arrow obj e Q. rewrite wp_xval_unseal wp_lval_unseal.
    iIntros "H" (tu' Hsub) "#M". iIntros (K Φ) "HK".
    iApply (ignore_obj_sound with "M H"); [done|reflexivity|].
    iIntros (free1) "H". iApply ("H" $! tu' with "[//] M").
    iIntros (p free2) "T Q". wp_tau. by iApply ("HK" with "T Q").
  Qed.
End with_cpp.

End expr_agg_sound_F.
