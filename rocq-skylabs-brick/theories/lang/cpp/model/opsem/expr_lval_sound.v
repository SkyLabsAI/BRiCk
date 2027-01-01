(*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)

(** * Soundness of the rules for glvalues and for structural expressions

Each lemma of this file has the statement of an axiom of [logic/expr.v]
([RULE]). The proof uses the model of the weakest preconditions
([WpModel]). This file has the rules for variables and globals,
dereference, address-of, implicit expressions, the comma operator, the
conditional operator, the destruction of temporaries ([Eandclean]), no-op
casts, floating-point literals, enumeration constants, [sizeof] and
[alignof]. *)

Require Import skylabs.iris.extra.proofmode.proofmode.
Require Import skylabs.iris.extra.bi.errors.

Require Import skylabs.lang.cpp.logic.
Require Import skylabs.lang.cpp.model.opsem.sound_base.
Require Import skylabs.lang.cpp.model.opsem.aux_sound.

Module Type expr_lval_sound_F (Import Mem : OPSEM_MEM) (Import Env : OPSEM_ENV Mem)
    (Import aux_sound : aux_sound_F Mem Env).
Import Env.WPE Env.const Env.builtins Env.cptr Env.destroy Env.initializers Env.call Env.func Env.atomics Env.E Env.S Env.E__newdelete Env.E__bitfield.

#[local] Set Printing Coercions.

(** A machine value that represents a pointer is that pointer. *)
Lemma val_related_ptr {σ : genv} ty p w :
  val_related ty (Vptr p) w -> w = Vptr p.
Proof.
  move=> H. remember (Vptr p) as v eqn:Hv. induction H; subst; try done; auto.
Qed.

Section with_cpp.
  Context {thread_info : biIndex} {Σ : gFunctors} {CL : cpp_logic thread_info Σ}.
  Context {σ : genv}.

  (** The statement of the axiom [ax] of BRiCk. *)
  #[local] Notation RULE ax :=
    ltac:(let T := type of (ax thread_info Σ CL σ) in exact T) (only parsing).

  (** ** Variables *)

  (** [read_decl] for a declaration of reference type: the machine loads the
      reference. *)
  Lemma read_decl_ref_sound c e rty p (Q : ptr -> FreeTemps -> epred) K Φ :
    ty_eq (type_of e) rty ->
    plan σ c = Aload (Tref (erase_qualifiers rty)) p (fun w =>
      match w with Vptr r => (Fret (Rloc r 1), K) | _ => (Floop, K) end) ->
    (Exists r, (Exists q, p |-> primR (Tref (erase_qualifiers rty)) q (Vref r) ** True)
       //\\ Q r 1%free) ⊢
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
      rewrite (val_related_ptr _ _ _ Hw).
      iApply ("HK" with "[] Q").
      iApply (reference_to_ty_eq _ (erase_qualifiers rty)); last done.
      exact: ty_eq_trans (ty_eq_erase_r _).
  Qed.

  (** [read_decl] for a declaration of an object type: the location is the
      result. *)
  Lemma read_decl_obj_sound c e ty p (Q : ptr -> FreeTemps -> epred) K Φ :
    ty_eq (type_of e) ty ->
    plan σ c = Atau (Fret (Rloc p 1), K) ->
    reference_to (erase_qualifiers ty) p ** Q p 1%free ⊢
    (∀ p free, reference_to (type_of e) p -∗ Q p free -∗ WPm (Fret (Rloc p free), K) Φ) -∗
    WPm c Φ.
  Proof.
    move=> Hty Hplan. iIntros "[#R Q] HK".
    iApply mwp_tau; first exact: Hplan. iNext. iApply ("HK" with "[] Q").
    iApply (reference_to_ty_eq _ (erase_qualifiers ty)); last done.
    exact: ty_eq_trans (ty_eq_erase_r _).
  Qed.

  Lemma wp_lval_var : RULE (@E_rules.wp_lval_var).
  Proof.
    intros tu ρ ty x Q. rewrite wp_lval_unseal.
    iIntros "H" (tu' Hsub) "#M". iIntros (K Φ) "HK".
    destruct (static_ok VCl (Evar x ty)) eqn:Hok; last by iApply mwp_loop; rewrite /= Hok.
    destruct (get_location ρ x) as [p|] eqn:Hloc;
      last by iApply mwp_loop; rewrite /= Hok Hloc.
    have Hp : _local ρ x = p by rewrite /_local Hloc.
    have Hty := Is_true_true_2 _ Hok. move: Hty. rewrite /static_ok /read_decl Hp.
    destruct (drop_qualifiers ty) eqn:Hd => Hty.
    all: try by iApply (read_decl_ref_sound with "H HK"); [exact: Hty|rewrite /= Hok Hloc Hd].
    all: by iApply (read_decl_obj_sound with "H HK"); [exact: Hty|rewrite /= Hok Hloc Hd].
  Qed.

  Lemma wp_lval_global : RULE (@E_rules.wp_lval_global).
  Proof.
    intros tu ρ ty x Q. rewrite wp_lval_unseal.
    iIntros "H" (tu' Hsub) "#M". iIntros (K Φ) "HK".
    destruct (static_ok VCl (Eglobal x ty)) eqn:Hok; last by iApply mwp_loop; rewrite /= Hok.
    have Hty := Is_true_true_2 _ Hok. move: Hty. rewrite /static_ok /read_decl.
    destruct (drop_qualifiers ty) eqn:Hd => Hty.
    all: try by iApply (read_decl_ref_sound with "H HK"); [exact: Hty|rewrite /= Hok Hd].
    all: by iApply (read_decl_obj_sound with "H HK"); [exact: Hty|rewrite /= Hok Hd].
  Qed.

  (** ** Dereference and address-of *)

  Lemma wp_lval_deref : RULE (@E_rules.wp_lval_deref).
  Proof.
    intros tu ρ ty e Q. rewrite wp_lval_unseal wp_operand_unseal.
    iIntros "H" (tu' Hsub) "#M". iIntros (K Φ) "HK".
    wp_tau. iApply ("H" $! tu' with "[//] M"). iIntros (v free) "_ H". iIntros (w Hw).
    destruct v; try by iDestruct "H" as "[]".
    rewrite (val_related_ptr _ _ _ Hw). iDestruct "H" as "[#R Q]".
    iApply mwp_mem; first done.
    iSplit.
    { iIntros (m) "Hm". iDestruct (mem_interp_ref with "Hm R") as %Hr.
      iPureIntro. split; [by split|]. by move=> c' [_ ->]. }
    iNext. iApply ("HK" with "[R] Q").
    change (type_of (Ederef e ty)) with ty. by iApply reference_to_erase.
  Qed.

  Lemma wp_operand_addrof : RULE (@E_rules.wp_operand_addrof).
  Proof.
    intros tu ρ e Q. rewrite wp_lval_unseal wp_operand_unseal.
    iIntros "H" (tu' Hsub) "#M". iIntros (K Φ) "HK".
    destruct (static_ok VCo (Eaddrof e)) eqn:Hok; last by iApply mwp_loop; rewrite /= Hok.
    have Hty : ty_eq (type_of (Eaddrof e)) (Tptr (type_of e)) by apply Is_true_true.
    iApply mwp_tau; first by rewrite /= Hok. iNext.
    iApply ("H" $! tu' with "[//] M"). iIntros (p free) "#R Q".
    wp_tau. iApply ("HK" with "[] Q"); last done.
    iApply (has_type_ty_eq _ _ _ Hty). rewrite has_type_ptr'.
    iDestruct (reference_to_elim with "R") as "(% & _ & $ & _)". done.
  Qed.

  (** ** Implicit expressions *)

  Lemma wp_lval_implicit : RULE (@E_rules.wp_lval_implicit).
  Proof.
    intros tu ρ e Q. rewrite wp_lval_unseal.
    iIntros "H" (tu' Hsub) "#M". iIntros (K Φ) "HK".
    wp_tau. iApply ("H" $! tu' with "[//] M"). iIntros (p free) "T Q".
    iApply ("HK" with "T Q").
  Qed.

  Lemma wp_xval_implicit : RULE (@E_rules.wp_xval_implicit).
  Proof.
    intros tu ρ e Q. rewrite wp_xval_unseal.
    iIntros "H" (tu' Hsub) "#M". iIntros (K Φ) "HK".
    wp_tau. iApply ("H" $! tu' with "[//] M"). iIntros (p free) "T Q".
    iApply ("HK" with "T Q").
  Qed.

  Lemma wp_operand_implicit : RULE (@E_rules.wp_operand_implicit).
  Proof.
    intros tu ρ e Q. rewrite wp_operand_unseal.
    iIntros "H" (tu' Hsub) "#M". iIntros (K Φ) "HK".
    wp_tau. iApply ("H" $! tu' with "[//] M"). iIntros (v free) "T Q". iIntros (w Hw).
    iApply ("HK" with "T Q"). done.
  Qed.

  (** ** The choice between expressions *)

  Lemma wp_lval_choice : RULE (@E_rules.wp_lval_choice).
  Proof.
    intros tu ρ e es Q. revert e. induction es as [|e2 es IH] => e.
    - rewrite big_andL_singleton wp_lval_unseal.
      iIntros "H" (tu' Hsub) "#M". iIntros (K Φ) "HK".
      wp_tau. iApply ("H" $! tu' with "[//] M"). iIntros (p free) "T Q". iApply ("HK" with "T Q").
    - rewrite big_andL_cons IH wp_lval_unseal.
      iIntros "H" (tu' Hsub) "#M". iIntros (K Φ) "HK".
      destruct (static_ok VCl (Echoice (e :: e2 :: es))) eqn:Hok;
        last by iApply mwp_loop; rewrite /= Hok.
      have Hty : ty_eq (type_of (Echoice (e :: e2 :: es))) (type_of e2) by apply Is_true_true.
      iApply mwp_choice; first by rewrite /= Hok. iNext. iSplit.
      + iDestruct "H" as "[H _]". iApply ("H" $! tu' with "[//] M"). iIntros (p free) "T Q". iApply ("HK" with "T Q").
      + iDestruct "H" as "[_ H]". iApply ("H" $! tu' with "[//] M"). iIntros (p free) "T Q".
        iApply ("HK" with "[T] Q"). by rewrite (reference_to_ty_eq _ _ _ Hty).
  Qed.

  Lemma wp_xval_choice : RULE (@E_rules.wp_xval_choice).
  Proof.
    intros tu ρ e es Q. revert e. induction es as [|e2 es IH] => e.
    - rewrite big_andL_singleton wp_xval_unseal.
      iIntros "H" (tu' Hsub) "#M". iIntros (K Φ) "HK".
      wp_tau. iApply ("H" $! tu' with "[//] M"). iIntros (p free) "T Q". iApply ("HK" with "T Q").
    - rewrite big_andL_cons IH wp_xval_unseal.
      iIntros "H" (tu' Hsub) "#M". iIntros (K Φ) "HK".
      destruct (static_ok VCx (Echoice (e :: e2 :: es))) eqn:Hok;
        last by iApply mwp_loop; rewrite /= Hok.
      have Hty : ty_eq (type_of (Echoice (e :: e2 :: es))) (type_of e2) by apply Is_true_true.
      iApply mwp_choice; first by rewrite /= Hok. iNext. iSplit.
      + iDestruct "H" as "[H _]". iApply ("H" $! tu' with "[//] M"). iIntros (p free) "T Q". iApply ("HK" with "T Q").
      + iDestruct "H" as "[_ H]". iApply ("H" $! tu' with "[//] M"). iIntros (p free) "T Q".
        iApply ("HK" with "[T] Q"). by rewrite (reference_to_ty_eq _ _ _ Hty).
  Qed.

  Lemma wp_operand_choice : RULE (@E_rules.wp_operand_choice).
  Proof.
    intros tu ρ e es Q. revert e. induction es as [|e2 es IH] => e.
    - rewrite big_andL_singleton wp_operand_unseal.
      iIntros "H" (tu' Hsub) "#M". iIntros (K Φ) "HK".
      wp_tau. iApply ("H" $! tu' with "[//] M"). iIntros (v free) "T Q". iIntros (w Hw).
      iApply ("HK" with "T Q"). done.
    - rewrite big_andL_cons IH wp_operand_unseal.
      iIntros "H" (tu' Hsub) "#M". iIntros (K Φ) "HK".
      destruct (static_ok VCo (Echoice (e :: e2 :: es))) eqn:Hok;
        last by iApply mwp_loop; rewrite /= Hok.
      have Hty : ty_eq (type_of (Echoice (e :: e2 :: es))) (type_of e2) by apply Is_true_true.
      iApply mwp_choice; first by rewrite /= Hok. iNext. iSplit.
      + iDestruct "H" as "[H _]". iApply ("H" $! tu' with "[//] M"). iIntros (v free) "T Q". iIntros (w Hw).
        iApply ("HK" with "T Q"). done.
      + iDestruct "H" as "[_ H]". iApply ("H" $! tu' with "[//] M"). iIntros (v free) "T Q". iIntros (w Hw).
        iApply ("HK" with "[T] Q").
        * by iApply (has_type_ty_eq _ _ _ Hty).
        * iPureIntro. apply: val_related_ty_eq Hw. exact: ty_eq_sym.
  Qed.

  (** ** The comma operator *)

  Lemma wp_lval_comma : RULE (@E_rules.wp_lval_comma).
  Proof.
    intros tu ρ e1 e2 Q. rewrite wp_lval_unseal.
    iIntros "H" (tu' Hsub) "#M". iIntros (K Φ) "HK".
    wp_tau. iApply (discard_sound with "M H"); first done.
    iIntros (free1) "H". wp_tau.
    iApply ("H" $! tu' with "[//] M"). iIntros (p free2) "T Q".
    wp_tau. iApply ("HK" with "T Q").
  Qed.

  Lemma wp_xval_comma : RULE (@E_rules.wp_xval_comma).
  Proof.
    intros tu ρ e1 e2 Q. rewrite wp_xval_unseal.
    iIntros "H" (tu' Hsub) "#M". iIntros (K Φ) "HK".
    wp_tau. iApply (discard_sound with "M H"); first done.
    iIntros (free1) "H". wp_tau.
    iApply ("H" $! tu' with "[//] M"). iIntros (p free2) "T Q".
    wp_tau. iApply ("HK" with "T Q").
  Qed.

  Lemma wp_operand_comma : RULE (@E_rules.wp_operand_comma).
  Proof.
    intros tu ρ e1 e2 Q. rewrite wp_operand_unseal.
    iIntros "H" (tu' Hsub) "#M". iIntros (K Φ) "HK".
    wp_tau. iApply (discard_sound with "M H"); first done.
    iIntros (free1) "H". wp_tau.
    iApply ("H" $! tu' with "[//] M"). iIntros (v free2) "T Q". iIntros (w Hw).
    wp_tau. iApply ("HK" with "T Q"). done.
  Qed.

  (** ** The conditional operator *)

  Lemma wp_lval_condition : RULE (@E_rules.wp_lval_condition).
  Proof.
    intros tu ρ ty tst th el Q. rewrite wp_lval_unseal wp_operand_unseal.
    iIntros "H" (tu' Hsub) "#M". iIntros (K Φ) "HK".
    destruct (static_ok VCl (Eif tst th el ty)) eqn:Hok;
      last by iApply mwp_loop; rewrite /= Hok.
    move: (Hok); rewrite /static_ok => /andb_true_iff [/Is_true_true Hth /Is_true_true Hel].
    iApply mwp_tau; first by rewrite /= Hok. iNext.
    iApply ("H" $! tu' with "[//] M"). iIntros (v free) "_ H". iIntros (w Hw).
    destruct (is_true v) as [b|] eqn:Hb; last by iDestruct (ERROR_elim with "H") as "[]".
    iApply (truth_sound _ v w b); [done|done|done|]. iNext.
    destruct b.
    - iApply ("H" $! tu' with "[//] M"). iIntros (p free') "T Q". wp_tau.
      iApply ("HK" with "[T] Q"). by iApply (reference_to_ty_eq with "T").
    - iApply ("H" $! tu' with "[//] M"). iIntros (p free') "T Q". wp_tau.
      iApply ("HK" with "[T] Q"). by iApply (reference_to_ty_eq with "T").
  Qed.

  Lemma wp_xval_condition : RULE (@E_rules.wp_xval_condition).
  Proof.
    intros tu ρ ty tst th el Q. rewrite wp_xval_unseal wp_operand_unseal.
    iIntros "H" (tu' Hsub) "#M". iIntros (K Φ) "HK".
    destruct (static_ok VCx (Eif tst th el ty)) eqn:Hok;
      last by iApply mwp_loop; rewrite /= Hok.
    move: (Hok); rewrite /static_ok => /andb_true_iff [/Is_true_true Hth /Is_true_true Hel].
    iApply mwp_tau; first by rewrite /= Hok. iNext.
    iApply ("H" $! tu' with "[//] M"). iIntros (v free) "_ H". iIntros (w Hw).
    destruct (is_true v) as [b|] eqn:Hb; last by iDestruct (ERROR_elim with "H") as "[]".
    iApply (truth_sound _ v w b); [done|done|done|]. iNext.
    destruct b.
    - iApply ("H" $! tu' with "[//] M"). iIntros (p free') "T Q". wp_tau.
      iApply ("HK" with "[T] Q"). by iApply (reference_to_ty_eq with "T").
    - iApply ("H" $! tu' with "[//] M"). iIntros (p free') "T Q". wp_tau.
      iApply ("HK" with "[T] Q"). by iApply (reference_to_ty_eq with "T").
  Qed.

  Lemma wp_operand_condition : RULE (@E_rules.wp_operand_condition).
  Proof.
    intros tu ρ ty tst th el Q. rewrite wp_operand_unseal.
    iIntros "H" (tu' Hsub) "#M". iIntros (K Φ) "HK".
    destruct (static_ok VCo (Eif tst th el ty)) eqn:Hok;
      last by iApply mwp_loop; rewrite /= Hok.
    move: (Hok); rewrite /static_ok => /andb_true_iff [/Is_true_true Hth /Is_true_true Hel].
    iApply mwp_tau; first by rewrite /= Hok. iNext.
    iApply ("H" $! tu' with "[//] M"). iIntros (v free) "_ H". iIntros (w Hw).
    destruct (is_true v) as [b|] eqn:Hb; last by iDestruct (ERROR_elim with "H") as "[]".
    iApply (truth_sound _ v w b); [done|done|done|]. iNext.
    destruct b.
    - iApply ("H" $! tu' with "[//] M"). iIntros (v' free') "T Q". iIntros (w' Hw'). wp_tau.
      iApply ("HK" with "[T] Q").
      + by iApply (has_type_ty_eq with "T").
      + iPureIntro. apply: val_related_ty_eq Hw'. exact: ty_eq_sym.
    - iApply ("H" $! tu' with "[//] M"). iIntros (v' free') "T Q". iIntros (w' Hw'). wp_tau.
      iApply ("HK" with "[T] Q").
      + by iApply (has_type_ty_eq with "T").
      + iPureIntro. apply: val_related_ty_eq Hw'. exact: ty_eq_sym.
  Qed.

  (** ** The destruction of temporaries *)

  Lemma wp_lval_clean : RULE (@E_rules.wp_lval_clean).
  Proof.
    intros tu ρ e Q. rewrite wp_lval_unseal.
    iIntros "H" (tu' Hsub) "#M". iIntros (K Φ) "HK".
    wp_tau. iApply ("H" $! tu' with "[//] M"). iIntros (p free) "T H".
    wp_tau. iApply (interp_sound with "M H"); first done.
    iIntros "Q". wp_tau. iApply ("HK" with "T Q").
  Qed.

  Lemma wp_xval_clean : RULE (@E_rules.wp_xval_clean).
  Proof.
    intros tu ρ e Q. rewrite wp_xval_unseal.
    iIntros "H" (tu' Hsub) "#M". iIntros (K Φ) "HK".
    wp_tau. iApply ("H" $! tu' with "[//] M"). iIntros (p free) "T H".
    wp_tau. iApply (interp_sound with "M H"); first done.
    iIntros "Q". wp_tau. iApply ("HK" with "T Q").
  Qed.

  Lemma wp_operand_clean : RULE (@E_rules.wp_operand_clean).
  Proof.
    intros tu ρ e Q. rewrite wp_operand_unseal.
    iIntros "H" (tu' Hsub) "#M". iIntros (K Φ) "HK".
    wp_tau. iApply ("H" $! tu' with "[//] M"). iIntros (v free) "T H". iIntros (w Hw).
    wp_tau. iApply (interp_sound with "M H"); first done.
    iIntros "Q". wp_tau. iApply ("HK" with "T Q"). done.
  Qed.

  (** ** No-op casts *)

  Lemma wp_operand_cast_noop : RULE (@E_rules.wp_operand_cast_noop).
  Proof.
    intros tu ρ ty e Q. rewrite wp_operand_unseal.
    iIntros "H" (tu' Hsub) "#M". iIntros (K Φ) "HK".
    destruct (static_ok VCo (Ecast (Cnoop ty) e)) eqn:Hok;
      last by iApply mwp_loop; rewrite /= Hok.
    move: (Hok); rewrite /static_ok => /andb_true_iff [/Is_true_true Hty /Is_true_true Hty'].
    iApply mwp_tau; first by rewrite /= Hok. iNext.
    iApply ("H" $! tu' with "[//] M"). iIntros (v free) "_ [T Q]". iIntros (w Hw).
    iApply ("HK" with "[T] Q").
    - by iApply (has_type_ty_eq with "T").
    - iPureIntro. apply: val_related_ty_eq Hw. apply ty_eq_sym. exact: ty_eq_trans Hty'.
  Qed.

  Lemma wp_lval_cast_noop : RULE (@E_rules.wp_lval_cast_noop).
  Proof.
    intros tu ρ ty e Q. rewrite /wp_glval wp_lval_unseal wp_xval_unseal.
    iIntros "H" (tu' Hsub) "#M". iIntros (K Φ) "HK".
    destruct (static_ok VCl (Ecast (Cnoop (Tref ty)) e)) eqn:Hok;
      last by iApply mwp_loop; rewrite /= Hok.
    have Hty : ty_eq (type_of (Ecast (Cnoop (Tref ty)) e)) ty by apply Is_true_true.
    destruct (valcat_of e) eqn:Hvc.
    2: by iApply mwp_loop; rewrite /= Hok /glval_cat Hvc.
    all: iApply mwp_tau; first by rewrite /= Hok /glval_cat Hvc.
    all: iNext; iApply ("H" $! tu' with "[//] M"); iIntros (p free) "_ [R Q]".
    all: iApply ("HK" with "[R] Q"); by iApply (reference_to_ty_eq with "R").
  Qed.

  Lemma wp_xval_cast_noop : RULE (@E_rules.wp_xval_cast_noop).
  Proof.
    intros tu ρ ty e Q. rewrite /wp_glval wp_lval_unseal wp_xval_unseal.
    iIntros "H" (tu' Hsub) "#M". iIntros (K Φ) "HK".
    destruct (static_ok VCx (Ecast (Cnoop (Trv_ref ty)) e)) eqn:Hok;
      last by iApply mwp_loop; rewrite /= Hok.
    have Hty : ty_eq (type_of (Ecast (Cnoop (Trv_ref ty)) e)) ty by apply Is_true_true.
    destruct (valcat_of e) eqn:Hvc.
    2: by iApply mwp_loop; rewrite /= Hok /glval_cat Hvc.
    all: iApply mwp_tau; first by rewrite /= Hok /glval_cat Hvc.
    all: iNext; iApply ("H" $! tu' with "[//] M"); iIntros (p free) "_ [R Q]".
    all: iApply ("HK" with "[R] Q"); by iApply (reference_to_ty_eq with "R").
  Qed.

  (** ** Floating-point literals *)

  Lemma wp_operand_float : RULE (@E_rules.wp_operand_float).
  Proof.
    intros tu ρ f v Q. rewrite wp_operand_unseal.
    iIntros "H" (tu' Hsub) "#M". iIntros (K Φ) "HK".
    wp_tau. iApply ("HK" with "[] H"); last done.
    iApply has_type_prop_has_type_noptr; first done.
    iPureIntro. exact: has_float_type.
  Qed.

  (** ** Enumeration constants *)

  Lemma wp_operand_enum_const : RULE (@E_rules.wp_operand_enum_const).
  Proof.
    intros tu ρ gn id e Q Hlook. rewrite wp_operand_unseal.
    iIntros "H" (tu' Hsub) "#M". iIntros (K Φ) "HK".
    have Hlook' := sub_module_preserves_gconstant _ _ _ _ _ Hsub Hlook.
    destruct (ty_eq (type_of e) (Tenum gn)) eqn:Hty.
    2: by iApply mwp_loop; rewrite /= Hlook' Hty andb_false_r.
    iApply mwp_tau; first by rewrite /= Hlook' Hty bool_decide_true.
    iNext. iApply ("H" $! tu' with "[//] M"). iIntros (v free) "T H". iIntros (w Hw).
    wp_tau. iApply (interp_sound with "M H"); first done.
    have HtyP : ty_eq (type_of e) (Tenum gn) by apply Is_true_true.
    iIntros "Q". wp_tau. iApply ("HK" with "[T] Q").
    - iApply (has_type_ty_eq _ (type_of e)); last done. exact: ty_eq_sym HtyP.
    - iPureIntro. exact: val_related_ty_eq Hw.
  Qed.

  (** ** [sizeof] and [alignof] *)

  Lemma wp_operand_sizeof : RULE (@E_rules.wp_operand_sizeof).
  Proof.
    intros tu ρ ety ty Q. rewrite wp_operand_unseal.
    iIntros "H" (tu' Hsub) "#M". iIntros (K Φ) "HK".
    destruct (ty_eq (type_of (Esizeof ety ty)) (abi.size_t_type (genv_abi σ))) eqn:Hok;
      last by iApply mwp_loop; rewrite /= /static_ok /= Hok.
    have Hty : ty_eq (type_of (Esizeof ety ty)) (abi.size_t_type (genv_abi σ)) by apply Is_true_true.
    iDestruct "H" as (sz) "(%Hsz & %Hsz_ty & Q)".
    iApply (mwp_pure_det _ _ (Fret (Rval (Vn sz) 1), K)).
    { rewrite /= /static_ok /= Hok. destruct ety; rewrite /= in Hsz; by rewrite Hsz. }
    { done. }
    { by move=> c' [_ ->]. }
    iNext. iApply ("HK" with "[] Q"); last done.
    iApply (has_type_ty_eq _ _ _ Hty).
    by iApply has_type_prop_has_type_noptr.
  Qed.

  (** The derived rule [wp_operand_sizeof_abi] of [EXPR_RULES]. *)
  Lemma wp_operand_sizeof_abi : RULE (@E_rules.wp_operand_sizeof_abi).
  Proof. intros tu ρ info HA. destruct HA as [<-]. exact: wp_operand_sizeof. Qed.

  Lemma wp_operand_alignof : RULE (@E_rules.wp_operand_alignof).
  Proof.
    intros tu ρ ety ty Q. rewrite wp_operand_unseal.
    iIntros "H" (tu' Hsub) "#M". iIntros (K Φ) "HK".
    destruct (ty_eq (type_of (Ealignof ety ty)) (abi.size_t_type (genv_abi σ))) eqn:Hok;
      last by iApply mwp_loop; rewrite /= /static_ok /= Hok.
    have Hty : ty_eq (type_of (Ealignof ety ty)) (abi.size_t_type (genv_abi σ)) by apply Is_true_true.
    iDestruct "H" as (al) "(%Hal & %Hal_ty & Q)".
    iApply (mwp_pure_det _ _ (Fret (Rval (Vn al) 1), K)).
    { rewrite /= /static_ok /= Hok. destruct ety; rewrite /= in Hal; by rewrite Hal. }
    { done. }
    { by move=> c' [_ ->]. }
    iNext. iApply ("HK" with "[] Q"); last done.
    iApply (has_type_ty_eq _ _ _ Hty).
    by iApply has_type_prop_has_type_noptr.
  Qed.

  (** The derived rule [wp_operand_alignof_abi] of [EXPR_RULES]. *)
  Lemma wp_operand_alignof_abi : RULE (@E_rules.wp_operand_alignof_abi).
  Proof. intros tu ρ info HA. destruct HA as [<-]. exact: wp_operand_alignof. Qed.

  (** ** [offsetof] *)

  Lemma wp_operand_offsetof : RULE (@E_rules.wp_operand_offsetof).
  Proof.
    intros tu ρ cls f ty Q. rewrite wp_operand_unseal.
    iIntros "H" (tu' Hsub) "#M". iIntros (K Φ) "HK".
    destruct (static_ok VCo (Eoffsetof (Tnamed cls) f ty)) eqn:Hok;
      last by iApply mwp_loop; rewrite /= Hok.
    move: (Hok); rewrite /static_ok => /andb_true_iff [/Is_true_true Hty /Is_true_true Hnp].
    iDestruct "H" as (off) "(%Hoff & %Hoff_ty & Q)".
    iApply mwp_assume; [by rewrite /= Hok Hoff|done|]. iNext.
    iApply ("HK" with "[] Q"); last done.
    iApply (has_type_ty_eq _ ty); first done.
    iApply has_type_prop_has_type_noptr; first done.
    iPureIntro. by apply has_type_prop_drop_qualifiers.
  Qed.
End with_cpp.

End expr_lval_sound_F.
