(*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)

(** * Soundness of the rules for small expression forms

Each lemma of this file has the statement of an axiom of [logic/expr.v]
([RULE]). The proof uses the model of the weakest preconditions
([WpModel]). This file has the rules for explicit casts of glvalues, the
initializer lists of scalars ([int{}] and [int{5}]), the pseudo destructors
of scalars, and the initializations by the comma operator, the conditional
operators and explicit casts, the opaque references, and the binary
conditional operator ([Eif2]). *)

Require Import skylabs.iris.extra.proofmode.proofmode.
Require Import skylabs.iris.extra.bi.errors.

Require Import skylabs.lang.cpp.logic.
Require Import skylabs.lang.cpp.logic.layout.
Require Import skylabs.lang.cpp.model.opsem.sound_base.
Require Import skylabs.lang.cpp.model.opsem.aux_sound.

Module Type expr_misc_sound_F (Import Mem : OPSEM_MEM) (Import Env : OPSEM_ENV Mem)
    (Import aux_sound : aux_sound_F Mem Env).
Import Env.WPE Env.const Env.builtins Env.cptr Env.destroy Env.initializers Env.call Env.func Env.atomics Env.E Env.S Env.E__newdelete Env.E__bitfield.

#[local] Set Printing Coercions.

Section with_cpp.
  Context {thread_info : biIndex} {Σ : gFunctors} {CL : cpp_logic thread_info Σ}.
  Context {σ : genv}.


  (** The statement of the axiom [ax] of BRiCk. *)
  #[local] Notation RULE ax :=
    ltac:(let T := type of (ax thread_info Σ CL σ) in exact T) (only parsing).

  (** ** Explicit casts of glvalues *)

  Lemma wp_lval_explicit_cast : RULE (@E_rules.wp_lval_explicit_cast).
  Proof.
    intros tu ρ s t e Q. rewrite wp_lval_unseal.
    iIntros "H" (tu' Hsub) "#M". iIntros (K Φ) "HK".
    destruct (static_ok VCl (Eexplicit_cast s t e)) eqn:Hok;
      last by iApply mwp_loop; rewrite /= Hok.
    have Hty : ty_eq (type_of (Eexplicit_cast s t e)) (type_of e)
      by move: Hok; rewrite /static_ok => /Is_true_true.
    iApply mwp_tau; first by rewrite /= Hok. iNext.
    iApply ("H" $! tu' with "[//] M"). iIntros (p free) "R Q".
    iApply ("HK" with "[R] Q"). by iApply (reference_to_ty_eq with "R").
  Qed.

  Lemma wp_xval_explicit_cast : RULE (@E_rules.wp_xval_explicit_cast).
  Proof.
    intros tu ρ s t e Q. rewrite wp_xval_unseal.
    iIntros "H" (tu' Hsub) "#M". iIntros (K Φ) "HK".
    destruct (static_ok VCx (Eexplicit_cast s t e)) eqn:Hok;
      last by iApply mwp_loop; rewrite /= Hok.
    have Hty : ty_eq (type_of (Eexplicit_cast s t e)) (type_of e)
      by move: Hok; rewrite /static_ok => /Is_true_true.
    iApply mwp_tau; first by rewrite /= Hok. iNext.
    iApply ("H" $! tu' with "[//] M"). iIntros (p free) "R Q".
    iApply ("HK" with "[R] Q"). by iApply (reference_to_ty_eq with "R").
  Qed.

  (** ** Opaque references *)

  (** The machine reads the variable [localname.opaque n]. *)
  Lemma wp_lval_opaque_ref : RULE (@E_rules.wp_lval_opaque_ref).
  Proof.
    intros tu n ρ t Q. rewrite wp_lval_unseal.
    iIntros "H" (tu' Hsub) "#M". iIntros (K Φ) "HK".
    destruct (static_ok VCl (Eopaque_ref n (Tref t))) eqn:Hok;
      last by iApply mwp_loop; rewrite /= Hok.
    have Hty : ty_eq (type_of (Eopaque_ref n (Tref t)))
      (type_of (Evar (localname.opaque n) t)) by apply Is_true_true.
    iApply mwp_tau; first by rewrite /= Hok. iNext.
    iApply ("H" $! tu' with "[//] M"). iIntros (p free) "R Q".
    iApply ("HK" with "[R] Q"). by iApply (reference_to_ty_eq with "R").
  Qed.

  Lemma wp_xval_opaque_ref : RULE (@E_rules.wp_xval_opaque_ref).
  Proof.
    intros tu n ρ t Q. rewrite wp_xval_unseal wp_lval_unseal.
    iIntros "H" (tu' Hsub) "#M". iIntros (K Φ) "HK".
    destruct (static_ok VCx (Eopaque_ref n (Trv_ref t))) eqn:Hok;
      last by iApply mwp_loop; rewrite /= Hok.
    have Hty : ty_eq (type_of (Eopaque_ref n (Trv_ref t)))
      (type_of (Evar (localname.opaque n) t)) by apply Is_true_true.
    iApply mwp_tau; first by rewrite /= Hok. iNext.
    iApply ("H" $! tu' with "[//] M"). iIntros (p free) "R Q".
    iApply ("HK" with "[R] Q"). by iApply (reference_to_ty_eq with "R").
  Qed.

  (** The machine reads the variable [localname.opaque n] with an
      lvalue-to-rvalue conversion. *)
  Lemma wp_operand_opaque_ref : RULE (@E_rules.wp_operand_opaque_ref).
  Proof.
    intros tu n ρ t Q Hval. rewrite wp_operand_unseal.
    iIntros "H" (tu' Hsub) "#M". iIntros (K Φ) "HK".
    destruct (static_ok VCo (Eopaque_ref n t)) eqn:Hok;
      last by iApply mwp_loop; rewrite /= Hok.
    have Hty : ty_eq (type_of (Eopaque_ref n t))
      (type_of (Ecast Cl2r (Evar (localname.opaque n) t))) by apply Is_true_true.
    iApply mwp_tau; first by rewrite /= Hok (Is_true_true_1 _ Hval). iNext.
    iApply ("H" $! tu' with "[//] M"). iIntros (v free) "T Q". iIntros (w Hw).
    iApply ("HK" with "[T] Q").
    - by iApply (has_type_ty_eq with "T").
    - iPureIntro. apply: val_related_ty_eq Hw. exact: ty_eq_sym.
  Qed.

  (** ** The binary conditional operator ([Eif2]) *)

  (** The machine evaluates the common operand to the location that
      [localname.opaque n] denotes ([plan_cond2_common]), then gives it to the
      frame [k]. *)
  Lemma cond2_common_sound tu tu' ρ common c k K (P : ptr -> FreeTemps.t -> epred) Φ :
    sub_module tu tu' -> plan σ c = plan_cond2_common tu' ρ common k K ->
    denoteModule tu' -∗ wp_cond2_common tu ρ common P -∗
    (∀ p free, P p free -∗ WPm (Fret (Rloc p free), k :: K) Φ) -∗
    WPm c Φ.
  Proof.
    iIntros (Hsub Hp) "#M H HK".
    rewrite /wp_cond2_common /wp_glval. rewrite /plan_cond2_common /glval_cat in Hp.
    destruct (valcat_of common).
    2:{ destruct (is_value_type (type_of common));
          last by iDestruct (ERROR_elim with "H") as "[]".
        rewrite wp_xval_unseal. iApply mwp_tau; first exact: Hp. iNext.
        iApply ("H" $! tu' with "[//] M"). iIntros (p free) "_ Q". by iApply "HK". }
    1: rewrite wp_lval_unseal. 2: rewrite wp_xval_unseal.
    all: iApply mwp_tau; first exact: Hp; iNext.
    all: iApply ("H" $! tu' with "[//] M"); iIntros (p free) "_ Q"; by iApply "HK".
  Qed.

  Lemma wp_lval_condition2 : RULE (@E_rules.wp_lval_condition2).
  Proof.
    intros tu ρ n ty common tst th el Q. rewrite wp_lval_unseal.
    iIntros "H" (tu' Hsub) "#M". iIntros (K Φ) "HK".
    destruct (static_ok VCl (Eif2 n common tst th el ty)) eqn:Hok;
      last by iApply mwp_loop; rewrite /= Hok.
    move: (Hok); rewrite /static_ok => /andb_true_iff [/Is_true_true Hth /Is_true_true Hel].
    iApply (cond2_common_sound with "M H"); [done|by rewrite /= Hok|].
    iIntros (p free) "H". wp_tau. rewrite /wp_test wp_operand_unseal.
    iApply ("H" $! tu' with "[//] M"). iIntros (v free'') "_ H". iIntros (w Hw).
    destruct (is_true v) as [b|] eqn:Hb; last by iDestruct (ERROR_elim with "H") as "[]".
    iApply (truth_sound _ v w b); [done|done|done|]. iNext.
    destruct b.
    all: iApply ("H" $! tu' with "[//] M"); iIntros (p' free') "T Q"; wp_tau.
    all: iApply ("HK" with "[T] Q"); by iApply (reference_to_ty_eq with "T").
  Qed.

  Lemma wp_xval_condition2 : RULE (@E_rules.wp_xval_condition2).
  Proof.
    intros tu ρ n ty common tst th el Q. rewrite wp_xval_unseal.
    iIntros "H" (tu' Hsub) "#M". iIntros (K Φ) "HK".
    destruct (static_ok VCx (Eif2 n common tst th el ty)) eqn:Hok;
      last by iApply mwp_loop; rewrite /= Hok.
    move: (Hok); rewrite /static_ok => /andb_true_iff [/Is_true_true Hth /Is_true_true Hel].
    iApply (cond2_common_sound with "M H"); [done|by rewrite /= Hok|].
    iIntros (p free) "H". wp_tau. rewrite /wp_test wp_operand_unseal.
    iApply ("H" $! tu' with "[//] M"). iIntros (v free'') "_ H". iIntros (w Hw).
    destruct (is_true v) as [b|] eqn:Hb; last by iDestruct (ERROR_elim with "H") as "[]".
    iApply (truth_sound _ v w b); [done|done|done|]. iNext.
    destruct b.
    all: iApply ("H" $! tu' with "[//] M"); iIntros (p' free') "T Q"; wp_tau.
    all: iApply ("HK" with "[T] Q"); by iApply (reference_to_ty_eq with "T").
  Qed.

  Lemma wp_operand_condition2 : RULE (@E_rules.wp_operand_condition2).
  Proof.
    intros tu ρ n ty common tst th el Q. rewrite wp_operand_unseal.
    iIntros "H" (tu' Hsub) "#M". iIntros (K Φ) "HK".
    destruct (static_ok VCo (Eif2 n common tst th el ty)) eqn:Hok;
      last by iApply mwp_loop; rewrite /= Hok.
    move: (Hok); rewrite /static_ok => /andb_true_iff [/Is_true_true Hth /Is_true_true Hel].
    iApply (cond2_common_sound with "M H"); [done|by rewrite /= Hok|].
    iIntros (p free) "H". wp_tau. rewrite /wp_test wp_operand_unseal.
    iApply ("H" $! tu' with "[//] M"). iIntros (v free'') "_ H". iIntros (w Hw).
    destruct (is_true v) as [b|] eqn:Hb; last by iDestruct (ERROR_elim with "H") as "[]".
    iApply (truth_sound _ v w b); [done|done|done|]. iNext.
    destruct b.
    all: iApply ("H" $! tu' with "[//] M"); iIntros (v' free') "T Q"; iIntros (w' Hw'); wp_tau.
    all: iApply ("HK" with "[T] Q");
      [by iApply (has_type_ty_eq with "T")
      |iPureIntro; apply: val_related_ty_eq Hw'; exact: ty_eq_sym].
  Qed.

  (** ** Initializer lists of scalars *)

  Lemma wp_operand_initlist_default : RULE (@E_rules.wp_operand_initlist_default).
  Proof.
    intros tu ρ t Q. rewrite wp_operand_unseal.
    iIntros "H" (tu' Hsub) "#M". iIntros (K Φ) "HK".
    destruct (static_ok VCo (Einitlist nil None t)) eqn:Hok;
      last by iApply mwp_loop; rewrite /= Hok.
    have Hty : ty_eq (type_of (Einitlist nil None t)) t by apply Is_true_true.
    destruct (get_default t) as [v|] eqn:Hd; last by iDestruct "H" as "[]".
    destruct (nonptr_prim_type t) eqn:Hnp; last by iApply mwp_loop; rewrite /= Hok Hd Hnp.
    iApply mwp_assume_em; first by rewrite /= Hok Hd Hnp. iIntros "!> %Hv".
    iApply ("HK" with "[] H"); last done.
    iApply (has_type_ty_eq _ t); first done.
    have Hnp' : nonptr_prim_type t by rewrite Hnp.
    iApply has_type_prop_has_type_noptr; first done.
    iPureIntro. by apply has_type_prop_drop_qualifiers.
  Qed.

  Lemma wp_operand_initlist_prim : RULE (@E_rules.wp_operand_initlist_prim).
  Proof.
    intros tu ρ t e Q. rewrite wp_operand_unseal.
    iIntros "H" (tu' Hsub) "#M". iIntros (K Φ) "HK".
    destruct (static_ok VCo (Einitlist [e] None t)) eqn:Hok;
      last by iApply mwp_loop; rewrite /= Hok.
    have Hty : ty_eq (type_of (Einitlist [e] None t)) t by apply Is_true_true.
    destruct (prim_initializable t) eqn:Hp; last by iDestruct "H" as "[]".
    destruct (ty_eq (type_of e) t) eqn:Hte; last by iApply mwp_loop; rewrite /= Hok Hp Hte.
    have Hte' : ty_eq (type_of e) (type_of (Einitlist [e] None t)).
    { apply: ty_eq_trans; [exact: Is_true_true_2 _ Hte|exact: ty_eq_sym]. }
    iApply mwp_tau; first by rewrite /= Hok Hp Hte. iNext.
    iApply ("H" $! tu' with "[//] M"). iIntros (v free) "T Q". iIntros (w Hw).
    iApply ("HK" with "[T] Q").
    - iApply (has_type_ty_eq with "T"). exact: ty_eq_sym.
    - iPureIntro. exact: val_related_ty_eq Hw.
  Qed.

  (** ** Pseudo destructors *)

  (** The destruction of a scalar object ([implicit_destruct_*]). *)
  Lemma pseudo_dtor_destruct t (p : ptr) :
    pseudo_dtor_type t -> p |-> anyR t 1$m ⊢ |={⊤}=> p |-> tblockR t 1$m.
  Proof.
    move=> Ht. rewrite -_at_fupd. apply _at_mono.
    rewrite -(fupd_mask_mono (↑pred_ns) ⊤); last done.
    destruct t => //=.
    - exact: implicit_destruct_ptr.
    - exact: implicit_destruct_int.
    - exact: implicit_destruct_bool.
    - exact: implicit_destruct_member_pointer.
    - exact: implicit_destruct_nullptr.
  Qed.

  (** The machine evaluates the glvalue [e'], then gives [Vvoid]. *)
  Lemma pseudo_dtor_sound tu tu' ρ E e' t (Q : val -> FreeTemps -> epred) K Φ :
    sub_module tu tu' ->
    pseudo_dtor_type t -> ty_eq (type_of E) Tvoid ->
    (forall vc, glval_cat e' = Some vc ->
       plan σ (Feval VCo tu' ρ E, K) = Atau (Feval vc tu' ρ e', KFdiscard :: KFconst Vvoid :: K)) ->
    (glval_cat e' = None -> plan σ (Feval VCo tu' ρ E, K) = Aloop) ->
    denoteModule tu' -∗
    wp_glval tu ρ e' (fun v free => v |-> anyR t 1$m ** (v |-> tblockR t 1$m -* Q Vvoid free)) -∗
    (∀ v free, has_type v (type_of E) -∗ Q v free -∗
       ∀ w, [| val_related (type_of E) v w |] -∗ WPm (Fret (Rval w free), K) Φ) -∗
    WPm (Feval VCo tu' ρ E, K) Φ.
  Proof.
    iIntros (Hsub Ht Hty Hplan Hloop) "#M H HK". rewrite /wp_glval /glval_cat in Hplan Hloop *.
    destruct (valcat_of e') eqn:Hvc.
    2: by iApply mwp_loop; apply Hloop.
    all: iApply mwp_tau; first by apply Hplan.
    all: iNext; rewrite ?wp_lval_unseal ?wp_xval_unseal.
    all: iApply ("H" $! tu' with "[//] M"); iIntros (p free) "_ [Ha Hk]".
    all: iMod (pseudo_dtor_destruct with "Ha") as "Hb"; first done.
    all: wp_tau; wp_tau.
    all: iApply ("HK" with "[] [Hk Hb]"); [|by iApply "Hk"|done].
    all: iApply (has_type_ty_eq _ Tvoid); [done|rewrite has_type_void; by iPureIntro].
  Qed.

  Lemma wp_operand_pseudo_destructor : RULE (@E_rules.wp_operand_pseudo_destructor).
  Proof.
    intros tu ρ e t Q. rewrite wp_operand_unseal.
    iIntros "H" (tu' Hsub) "#M". iIntros (K Φ) "HK".
    destruct (pseudo_dtor_type t) eqn:Ht; last by iApply mwp_loop; rewrite /= Ht.
    iApply (pseudo_dtor_sound with "M H HK"); [done|by rewrite Ht|by apply Is_true_true| |].
    - move=> vc Hvc. by rewrite /= Ht Hvc.
    - move=> Hvc. by rewrite /= Ht Hvc.
  Qed.

  Lemma wp_operand_pseudo_destructor_arrow : RULE (@E_rules.wp_operand_pseudo_destructor_arrow).
  Proof.
    intros tu ρ e t ety Hety Q. rewrite wp_operand_unseal.
    iIntros "H" (tu' Hsub) "#M". iIntros (K Φ) "HK".
    destruct (pseudo_dtor_type t) eqn:Ht; last by iApply mwp_loop; rewrite /= Ht.
    iApply (pseudo_dtor_sound with "M H HK"); [done|by rewrite Ht|by apply Is_true_true| |].
    - move=> vc Hvc. cbn in Hvc. injection Hvc as <-. by rewrite /= Ht Hety.
    - move=> Hvc. by cbn in Hvc.
  Qed.

  (** ** Initializations by a subexpression *)

  Lemma wp_init_choice : RULE (@E_rules.wp_init_choice).
  Proof.
    intros tu ρ ty e es p Q. revert e. induction es as [|e2 es IH] => e.
    - rewrite big_andL_singleton wp_init_unseal.
      iIntros "H" (tu' Hsub) "#M". iIntros (ty' Hty K Φ) "HK".
      wp_tau. by iApply ("H" $! tu' with "[//] M").
    - rewrite big_andL_cons IH wp_init_unseal.
      iIntros "H" (tu' Hsub) "#M". iIntros (ty' Hty K Φ) "HK".
      iApply mwp_choice; first done. iNext. iSplit.
      + iDestruct "H" as "[H _]". by iApply ("H" $! tu' with "[//] M").
      + iDestruct "H" as "[_ H]". by iApply ("H" $! tu' with "[//] M").
  Qed.

  Lemma wp_init_comma : RULE (@E_rules.wp_init_comma).
  Proof.
    intros. rewrite wp_init_unseal.
    iIntros "H" (tu' Hsub) "#M". iIntros (ty' Hty K Φ) "HK".
    wp_tau. iApply (discard_sound with "M H"); first done.
    iIntros (free1) "H". wp_tau.
    iApply ("H" $! tu' with "[//] M [//]"). iIntros (free2) "T Q".
    wp_tau. iApply ("HK" with "T Q").
  Qed.

  Lemma wp_init_condition : RULE (@E_rules.wp_init_condition).
  Proof.
    intros. rewrite wp_init_unseal wp_operand_unseal.
    iIntros "H" (tu' Hsub) "#M". iIntros (ty' Hty K Φ) "HK".
    wp_tau. iApply ("H" $! tu' with "[//] M"). iIntros (v free) "_ H". iIntros (w Hw).
    destruct (is_true v) as [b|] eqn:Hb; last by iDestruct (ERROR_elim with "H") as "[]".
    iApply (truth_sound _ v w b); [done|done|done|]. iNext.
    destruct b.
    all: iApply ("H" $! tu' with "[//] M [//]"); iIntros (free') "T Q".
    all: wp_tau; iApply ("HK" with "T Q").
  Qed.

  Lemma wp_init_condition2 : RULE (@E_rules.wp_init_condition2).
  Proof.
    intros. rewrite wp_init_unseal.
    iIntros "H" (tu' Hsub) "#M". iIntros (ty' Hty K Φ) "HK".
    iApply (cond2_common_sound with "M H"); [done|done|].
    iIntros (p free) "H". wp_tau. rewrite /wp_test wp_operand_unseal.
    iApply ("H" $! tu' with "[//] M"). iIntros (v free'') "_ H". iIntros (w Hw).
    destruct (is_true v) as [b|] eqn:Hb; last by iDestruct (ERROR_elim with "H") as "[]".
    iApply (truth_sound _ v w b); [done|done|done|]. iNext.
    destruct b.
    all: iApply ("H" $! tu' with "[//] M [//]"); iIntros (free') "T Q".
    all: wp_tau; iApply ("HK" with "T Q").
  Qed.

  Lemma wp_init_explicit_cast : RULE (@E_rules.wp_init_explicit_cast).
  Proof.
    intros. rewrite wp_init_unseal.
    iIntros "H" (tu' Hsub) "#M". iIntros (ty' Hty K Φ) "HK".
    wp_tau. iApply ("H" $! tu' with "[//] M [//]"). iIntros (free) "T Q".
    iApply ("HK" with "T Q").
  Qed.
End with_cpp.

End expr_misc_sound_F.
