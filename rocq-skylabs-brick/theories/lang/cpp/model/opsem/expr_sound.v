(*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)

(** * Soundness of the rules for expressions

Each lemma of this file has the statement of an axiom of [logic/expr.v]
([RULE]). The proof uses the model of the weakest preconditions
([WpModel]). *)

Require Import skylabs.iris.extra.proofmode.proofmode.

Require Import skylabs.lang.cpp.logic.
Require Import skylabs.lang.cpp.model.opsem.sound_base.

Module Type expr_sound_F (Import Mem : OPSEM_MEM) (Import Env : OPSEM_ENV Mem).
Import Env.WPE Env.const Env.builtins Env.cptr Env.destroy Env.initializers Env.call Env.func Env.atomics Env.E Env.S Env.E__newdelete Env.E__bitfield.

#[local] Set Printing Coercions.

Section with_cpp.
  Context {thread_info : biIndex} {Σ : gFunctors} {CL : cpp_logic thread_info Σ}.
  Context {σ : genv}.

  (** The statement of the axiom [ax] of BRiCk. *)
  #[local] Notation RULE ax :=
    ltac:(let T := type of (ax thread_info Σ CL σ) in exact T) (only parsing).

  (** ** Literals *)

  Lemma wp_operand_bool : RULE (@E_rules.wp_operand_bool).
  Proof.
    intros tu ρ b Q. rewrite wp_operand_unseal.
    iIntros "H" (tu' Hsub) "#M". iIntros (K Φ) "HK".
    wp_tau. iApply ("HK" with "[] H"); last done.
    rewrite has_type_nonptr //. iPureIntro. apply has_type_prop_bool. by eauto.
  Qed.

  Lemma wp_operand_int : RULE (@E_rules.wp_operand_int).
  Proof.
    intros tu ρ n ty Q. rewrite wp_operand_unseal.
    iIntros "H" (tu' Hsub) "#M". iIntros (K Φ) "HK".
    destruct (static_ok VCo (Eint n ty)) eqn:Hok; last by iApply mwp_loop; rewrite /= Hok.
    move: (Hok); rewrite /static_ok => /andb_true_iff [/Is_true_true Hty /Is_true_true Hnp].
    iDestruct "H" as "[%Hn H]".
    iApply mwp_assume; [by rewrite /= Hok|done|]. iNext.
    iApply ("HK" with "[] H"); last done.
    iApply (has_type_ty_eq _ ty); first done.
    iApply has_type_prop_has_type_noptr; first done.
    iPureIntro. by apply has_type_prop_drop_qualifiers.
  Qed.

  Lemma wp_operand_char : RULE (@E_rules.wp_operand_char).
  Proof.
    intros tu ρ c cty Q. rewrite wp_operand_unseal.
    iIntros "H" (tu' Hsub) "#M". iIntros (K Φ) "HK".
    destruct (static_ok VCo (Echar c (Tchar_ cty))) eqn:Hok;
      last by iApply mwp_loop; rewrite /= Hok.
    iApply mwp_assume_em; first by rewrite /= Hok. iIntros "!> %Hc".
    iApply ("HK" with "[] H"); last done.
    iApply has_type_prop_has_type_noptr; first done. done.
  Qed.

  Lemma wp_null : RULE (@E_rules.wp_null).
  Proof.
    intros tu ρ Q. rewrite wp_operand_unseal.
    iIntros "H" (tu' Hsub) "#M". iIntros (K Φ) "HK".
    wp_tau. iApply ("HK" with "[] H"); last done.
    by iApply has_type_nullptr'.
  Qed.

  (** ** Unary operators *)

  Lemma wp_operand_unop : RULE (@E_rules.wp_operand_unop).
  Proof.
    intros tu ρ o e ty Q. rewrite wp_operand_unseal.
    iIntros "H" (tu' Hsub) "#M". iIntros (K Φ) "HK".
    destruct (static_ok VCo (Eunop o e ty)) eqn:Hok;
      last by iApply mwp_loop; rewrite /= Hok.
    move: (Hok); rewrite /static_ok => /andb_true_iff [/Is_true_true Hty /Is_true_true Hnp].
    iApply mwp_tau; first by rewrite /= Hok. iNext.
    iDestruct (denoteModule_weaken with "M") as "#Mtu"; first done.
    iDestruct (observe [| tu ⊧ σ |] with "Mtu") as %Hmod.
    iApply ("H" $! tu' with "[//] M"). iIntros (v free) "#T H". iIntros (w Hw).
    iDestruct "H" as (v') "[%Hop Q]".
    have Hop' : eval_unop tu' o (drop_qualifiers (type_of e)) (drop_qualifiers ty) v v'
      by exact: eval_unop_mono Hop.
    have Hv' : has_type_prop v' (drop_qualifiers ty)
      by destruct (eval_unop_pure_well_typed _ _ _ _ _ Hop).
    iApply (mwp_pure_det _ _ (Fret (Rval v' free), KFany_nan (drop_qualifiers ty) :: K));
      first done.
    { exists v'. split; last done. exists v. split; last done.
      by apply (proj1 (val_related_drop _ _ _)). }
    { move=> c' [v'' [Hv'' ->]].
      suff -> : v'' = v' by done.
      eapply m_unop_det; first exact: Hv''.
      exists v. split; last done. by apply (proj1 (val_related_drop _ _ _)). }
    iNext. iApply (any_nan_sound _ _ _ _ _ Hv').
    iIntros "!>" (v'' Hn Hv''). iApply ("HK" with "[] [Q]"); [|by iApply "Q"|done].
    iApply (has_type_ty_eq _ ty); first done.
    iApply has_type_prop_has_type_noptr; first done.
    iPureIntro. by apply has_type_prop_drop_qualifiers.
  Qed.

  (** ** Lvalue-to-rvalue conversion *)

  Lemma is_float_object_type_has_type ty :
    is_float_object_type ty = true ->
    exists ft, forall v, has_type_prop v ty <-> exists f : float_type.car ft, v = Vfloat ft f.
  Proof.
    induction ty => //= Hf.
    - eexists => v. apply has_type_prop_float.
    - have [ft Hft] := IHty Hf. exists ft => v. by rewrite has_type_prop_realigned.
  Qed.

  Lemma is_float_object_type_has_type_noptr ty v :
    is_float_object_type ty = true -> [| has_type_prop v ty |] ⊢ has_type v ty.
  Proof.
    induction ty => //= Hf.
    - by apply has_type_prop_has_type_noptr.
    - rewrite has_type_prop_realigned has_type_realigned. exact: IHty.
  Qed.

  Lemma val_related_Vfloat_inv ty ft (f : float_type.car ft) w :
    val_related ty (Vfloat ft f) w -> w = Vfloat ft f.
  Proof.
    move Hv : (Vfloat ft f) => v Hrel. elim: Hrel Hv => //; naive_solver.
  Qed.

  Lemma wp_operand_cast_l2r : RULE (@E_rules.wp_operand_cast_l2r).
  Proof.
    intros tu ρ e Q. rewrite wp_operand_unseal /wp_glval.
    iIntros "H" (tu' Hsub) "#M". iIntros (K Φ) "HK".
    destruct (static_ok VCo (Ecast Cl2r e)) eqn:Hok;
      last by iApply mwp_loop; rewrite /= Hok.
    have Hty : ty_eq (type_of (Ecast Cl2r e)) (type_of e) by apply Is_true_true.
    have Hk : forall (p : ptr) (free : FreeTemps.t),
      (Exists v, (Exists q, p |-> initializedR (erase_qualifiers (type_of e)) q v ** True) //\\
                 load_result (erase_qualifiers (type_of e)) v (fun v' => Q v' free)) ⊢
      (∀ v free, has_type v (type_of (Ecast Cl2r e)) -∗ Q v free -∗
         ∀ w, [| val_related (type_of (Ecast Cl2r e)) v w |] -∗
         WPm (Fret (Rval w free), K) Φ) -∗
      WPm (Fret (Rloc p free), KFl2r (erase_qualifiers (type_of e)) ::
        (if is_float_object_type (erase_qualifiers (type_of e))
         then KFany_nan (erase_qualifiers (type_of e)) :: K else K)) Φ.
    { move=> p free. iIntros "H HK". iDestruct "H" as (v) "H".
      iApply (mwp_load _ _ _ _ v); first done.
      iSplit.
      - iDestruct "H" as "[H _]". iDestruct "H" as (q) "[H _]".
        iDestruct (initializedR_tptstoR_acc with "H") as (v') "(% & H & _)".
        iExists q, v'. by iFrame.
      - iAssert (has_type v (erase_qualifiers (type_of e))) as "#T".
        { iDestruct "H" as "[H _]". iDestruct "H" as (q) "[H _]".
          iApply (observe with "H"). }
        iDestruct (has_type_has_type_prop with "T") as %Hp.
        iDestruct "H" as "[_ Q]". iIntros "!>" (w Hw).
        rewrite (_ : init_checked _ && bool_decide (w = Vundef) = false); last first.
        { destruct (init_checked _) eqn:Hi => //=. rewrite bool_decide_false //.
          apply: init_checked_not_undef Hp Hw. by rewrite Hi. }
        have Hty' : ty_eq (type_of (Ecast Cl2r e)) (erase_qualifiers (type_of e))
          by exact: ty_eq_trans (ty_eq_erase_r _).
        rewrite /load_result. destruct (is_float_object_type _) eqn:Hf.
        + (* A floating-point type: [w] is [v], and each NaN can follow. *)
          have [ft Hft] := is_float_object_type_has_type _ Hf.
          have [f Hv] : exists f : float_type.car ft, v = Vfloat ft f by apply Hft.
          have ? : w = v by subst v; exact: val_related_Vfloat_inv Hw. subst w.
          iApply (any_nan_sound _ _ _ _ _ Hp). iIntros "!>" (v' Hn Hv').
          iApply ("HK" with "[] [Q]"); [|by iApply "Q"|by iPureIntro; constructor].
          iApply (has_type_ty_eq _ _ _ Hty').
          by iApply is_float_object_type_has_type_noptr.
        + iApply ("HK" with "[] Q").
          * by iApply (has_type_ty_eq _ _ _ Hty').
          * iPureIntro. apply: val_related_ty_eq Hw. exact: ty_eq_sym. }
    destruct (valcat_of e) eqn:Hvc.
    - rewrite wp_lval_unseal. iApply mwp_tau; first by rewrite /= Hok /glval_cat Hvc.
      iNext. iApply ("H" $! tu' with "[//] M"). iIntros (p free) "_ H".
      iApply (Hk with "H HK").
    - iApply mwp_loop. by rewrite /= Hok /glval_cat Hvc.
    - rewrite wp_xval_unseal. iApply mwp_tau; first by rewrite /= Hok /glval_cat Hvc.
      iNext. iApply ("H" $! tu' with "[//] M"). iIntros (p free) "_ H".
      iApply (Hk with "H HK").
  Qed.
End with_cpp.

End expr_sound_F.
