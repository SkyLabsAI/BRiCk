(*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)

(** * Soundness of the rules for casts and short-circuit operators

Each lemma of this file has the statement of an axiom of [logic/expr.v]
([RULE]). The proof uses the model of the weakest preconditions
([WpModel]). *)

Require Import skylabs.iris.extra.proofmode.proofmode.
Require Import skylabs.iris.extra.bi.errors.

Require Import skylabs.lang.cpp.logic.
Require Import skylabs.lang.cpp.logic.dispatch.
Require Import skylabs.lang.cpp.model.opsem.sound_base.
Require Import skylabs.lang.cpp.model.opsem.aux_sound.

Module Type expr_cast_sound_F (Import Mem : OPSEM_MEM) (Import Env : OPSEM_ENV Mem)
    (Import aux_sound : aux_sound_F Mem Env).
Import Env.WPE Env.const Env.builtins Env.cptr Env.destroy Env.initializers Env.call Env.func Env.atomics Env.E Env.S Env.E__newdelete Env.E__bitfield.

#[local] Set Printing Coercions.

(** ** Monotonicity of the conversions

The conversions of [semantics/cast.v] are definitions. They depend on the
translation unit only through [representation_type] (the underlying type of
an enumeration), [enum_value_range] and [language_version]. A larger unit
keeps the declarations of the enumerations and the ABI ([sub_module]). *)

Section mono.
  Context {σ : genv}.

  Lemma representation_type_sub_module tu tu' ty :
    sub_module tu tu' -> not_enum (representation_type tu ty) ->
    representation_type tu' ty = representation_type tu ty.
  Proof.
    rewrite /representation_type /underlying_type => Hsub Hne.
    destruct (drop_qualifiers ty) eqn:Hd; try done.
    case Hl: (tu.(types) !! gn) => [g|]; last by case: (Hne gn); rewrite Hl.
    destruct g; try by case: (Hne gn); rewrite Hl.
    by have [? ->] := sub_module_preserves_genum _ _ _ _ _ _ Hsub Hl.
  Qed.

  Lemma language_version_sub_module tu tu' :
    sub_module tu tu' -> language_version tu' = language_version tu.
  Proof. move=> Hsub. by rewrite /language_version (abi_compat _ _ Hsub). Qed.

  Lemma conv_int_not_enum tu from to v v' :
    conv_int tu from to v v' ->
    not_enum (representation_type tu from) /\ not_enum (representation_type tu to).
  Proof.
    rewrite /conv_int => -[_ H]. split => nm Heq; rewrite Heq in H.
    - done.
    - by destruct (representation_type tu from).
  Qed.

  Lemma conv_float_not_enum tu from to v v' :
    conv_float tu from to v v' ->
    not_enum (representation_type tu from) /\ not_enum (representation_type tu to).
  Proof.
    rewrite /conv_float => -[_ H]. split => nm Heq; rewrite Heq in H.
    - done.
    - by destruct (representation_type tu from).
  Qed.

  (** The field [conv_int_mono] of [OperatorMono] holds. It does not need
      [tu' ⊧ σ]. *)
  Lemma conv_int_sub_module tu tu' from to v v' :
    sub_module tu tu' -> conv_int tu from to v v' -> conv_int tu' from to v v'.
  Proof.
    move=> Hsub Hc. have [Hf Ht] := conv_int_not_enum _ _ _ _ _ Hc.
    move: Hc. rewrite /conv_int (representation_type_sub_module tu tu' from) //.
    rewrite (representation_type_sub_module tu tu' to) //.
    by rewrite (language_version_sub_module tu tu').
  Qed.

  Lemma conv_float_sub_module tu tu' from to v v' :
    sub_module tu tu' -> conv_float tu from to v v' -> conv_float tu' from to v v'.
  Proof.
    move=> Hsub Hc. have [Hf Ht] := conv_float_not_enum _ _ _ _ _ Hc.
    move: Hc. rewrite /conv_float (representation_type_sub_module tu tu' from) //.
    by rewrite (representation_type_sub_module tu tu' to).
  Qed.

  (** The field [enum_conv_ok_mono] of [OperatorMono] is false as it is
      stated. A counterexample: [tu] does not declare the enumeration [E],
      and [tu'] declares [E] without a fixed underlying type and with the
      range [0 .. 1]. Then [enum_conv_ok tu Tint (Tenum E) (Vint 5)] holds
      ([enum_value_range tu E = None]), but
      [enum_conv_ok tu' Tint (Tenum E) (Vint 5)] does not. The hypothesis
      [tu' ⊧ σ] does not exclude this. This lemma adds the hypothesis that
      [tu] declares the target enumeration ([not_enum]). Each rule of BRiCk
      that has [enum_conv_ok] also has a conversion ([conv_int] or
      [conv_float]) to the same target, which gives this hypothesis
      ([conv_int_not_enum], [conv_float_not_enum]). *)
  Lemma enum_conv_ok_sub_module tu tu' from to v :
    sub_module tu tu' -> not_enum (representation_type tu to) ->
    enum_conv_ok tu from to v -> enum_conv_ok tu' from to v.
  Proof.
    move=> Hsub Hne. rewrite /enum_conv_ok /enum_value_range.
    destruct (drop_qualifiers to) eqn:Hd; try done.
    have {}Hne : not_enum (default (Tenum gn) (underlying_type tu gn))
      by move: Hne; rewrite /representation_type Hd.
    rewrite /underlying_type in Hne.
    case Hl: (tu.(types) !! gn) => [g|]; last by case: (Hne gn); rewrite Hl.
    destruct g; try by case: (Hne gn); rewrite Hl.
    have [? ->] := sub_module_preserves_genum _ _ _ _ _ _ Hsub Hl.
    destruct o as [[lo hi]|]; last done.
    destruct (representation_type tu from) eqn:Hf; try done;
      rewrite (representation_type_sub_module tu tu' from) ?Hf //.
  Qed.

  Lemma zero_init_val_sub_module tu tu' ty v :
    sub_module tu tu' -> zero_init_val tu ty = Some v -> zero_init_val tu' ty = Some v.
  Proof.
    move=> Hsub. rewrite /zero_init_val.
    destruct (representation_type tu ty) eqn:Hr; try done;
      rewrite (representation_type_sub_module tu tu' ty) ?Hr //.
  Qed.
End mono.

(** ** Helpers *)

Lemma is_ptr_type_inv ty :
  is_ptr_type ty -> exists ty', drop_qualifiers ty = Tptr ty'.
Proof. rewrite /is_ptr_type. case: (drop_qualifiers ty) => //. by eauto. Qed.

Lemma val_related_ptr_type {σ : genv} ty v w :
  is_ptr_type ty -> val_related ty v w -> v = w.
Proof.
  move=> /is_ptr_type_inv [ty' Hd] /(proj1 (val_related_drop _ _ _)).
  rewrite Hd. by move=> /val_related_ptr_iff.
Qed.

Lemma is_float_type_nonptr ty : is_float_type ty -> nonptr_prim_type ty.
Proof. rewrite /is_float_type /nonptr_prim_type. by case: (drop_qualifiers ty). Qed.

Section with_cpp.
  Context {thread_info : biIndex} {Σ : gFunctors} {CL : cpp_logic thread_info Σ}.
  Context {σ : genv}.

  (** The statement of the axiom [ax] of BRiCk. *)
  #[local] Notation RULE ax :=
    ltac:(let T := type of (ax thread_info Σ CL σ) in exact T) (only parsing).

  Lemma has_type_bool_ty ty b : ty_eq ty Tbool -> ⊢ has_type (Vbool b) ty.
  Proof.
    move=> Hty. iApply (has_type_ty_eq _ Tbool); first done.
    rewrite has_type_nonptr //. iPureIntro. apply has_type_prop_bool. by eauto.
  Qed.

  (** ** Short-circuit operators *)

  Lemma type_of_seqand e1 e2 : type_of (Eseqand e1 e2) = Tbool.
  Proof. done. Qed.

  Lemma type_of_seqor e1 e2 : type_of (Eseqor e1 e2) = Tbool.
  Proof. done. Qed.

  (** The second operand: the conversion to [bool] ([KFtobool]). *)
  Lemma tobool_sound tu tu' ρ e (Q : val -> FreeTemps -> epred) free1 K Φ :
    sub_module tu tu' ->
    denoteModule tu' -∗
    wp_operand_m tu ρ e (fun v free2 =>
      match is_true v with
      | Some c => Q (Vbool c) (free2 >*> free1)%free
      | None => ERROR (is_true_None v)
      end) -∗
    (∀ b free, Q (Vbool b) free -∗ WPm (Fret (Rval (Vbool b) free), K) Φ) -∗
    WPm (Feval VCo tu' ρ e, KFtobool (type_of e) free1 :: K) Φ.
  Proof.
    iIntros (Hsub) "#M H HK". iApply ("H" $! tu' with "[//] M").
    iIntros (v free2) "_ H". iIntros (w Hw).
    destruct (is_true v) as [b|] eqn:Hb; last by iDestruct (ERROR_elim with "H") as "[]".
    iApply truth_sound; [done|exact Hw|exact Hb|]. iNext. by iApply "HK".
  Qed.

  Lemma wp_operand_seqand : RULE (@E_rules.wp_operand_seqand).
  Proof.
    intros tu ρ e1 e2 Q. rewrite wp_operand_unseal.
    iIntros "H" (tu' Hsub) "#M". iIntros (K Φ) "HK".
    wp_tau. iApply ("H" $! tu' with "[//] M"). iIntros (v free1) "_ H". iIntros (w Hw).
    destruct (is_true v) as [b|] eqn:Hb; last by iDestruct (ERROR_elim with "H") as "[]".
    iApply truth_sound; [done|exact Hw|exact Hb|]. iNext.
    have Hbool : forall b, ⊢ has_type (Vbool b) (type_of (Eseqand e1 e2)).
    { move=> b'. rewrite type_of_seqand. apply has_type_bool_ty, ty_eq_refl. }
    destruct b.
    - iApply (tobool_sound with "M H"); first done.
      iIntros (b free) "Q". iApply ("HK" with "[] Q"); last done. by iApply Hbool.
    - iApply ("HK" with "[] H"); last done. by iApply Hbool.
  Qed.

  Lemma wp_operand_seqor : RULE (@E_rules.wp_operand_seqor).
  Proof.
    intros tu ρ e1 e2 Q. rewrite wp_operand_unseal.
    iIntros "H" (tu' Hsub) "#M". iIntros (K Φ) "HK".
    wp_tau. iApply ("H" $! tu' with "[//] M"). iIntros (v free1) "_ H". iIntros (w Hw).
    destruct (is_true v) as [b|] eqn:Hb; last by iDestruct (ERROR_elim with "H") as "[]".
    iApply truth_sound; [done|exact Hw|exact Hb|]. iNext.
    have Hbool : forall b, ⊢ has_type (Vbool b) (type_of (Eseqor e1 e2)).
    { move=> b'. rewrite type_of_seqor. apply has_type_bool_ty, ty_eq_refl. }
    destruct b.
    - iApply ("HK" with "[] H"); last done. by iApply Hbool.
    - iApply (tobool_sound with "M H"); first done.
      iIntros (b free) "Q". iApply ("HK" with "[] Q"); last done. by iApply Hbool.
  Qed.
  (** ** Conversions to [bool] *)

  Lemma wp_operand_cast_int2bool : RULE (@E_rules.wp_operand_cast_int2bool).
  Proof.
    intros tu ρ e Q. rewrite wp_operand_unseal.
    iIntros "H" (tu' Hsub) "#M". iIntros (K Φ) "HK".
    destruct (static_ok VCo (Ecast Cint2bool e)) eqn:Hok;
      last by iApply mwp_loop; rewrite /= Hok.
    have Hty : ty_eq (type_of (Ecast Cint2bool e)) Tbool by apply Is_true_true.
    iApply mwp_tau; first by rewrite /= Hok. iNext.
    iApply ("H" $! tu' with "[//] M"). iIntros (v free) "_ H". iIntros (w Hw).
    iAssert (∃ b, [| int2bool v = Some b |] ∗ Q (Vbool b) free)%I with "[H]" as (b Hb) "Q".
    { destruct v; try by iDestruct (ERROR_elim with "H") as "[]".
      all: iExists _; iFrame "H"; done. }
    iApply (mwp_pure_det _ _ (Fret (Rval (Vbool b) free), K)); first done.
    { exists b. split; last done. by exists v. }
    { move=> c' [b' [Hb' ->]]. suff -> : b' = b by done.
      apply: m_int2bool_det; first exact: Hb'. by exists v. }
    iNext. iApply ("HK" with "[] Q"); last done. by iApply has_type_bool_ty.
  Qed.

  Lemma wp_operand_cast_ptr2bool : RULE (@E_rules.wp_operand_cast_ptr2bool).
  Proof.
    intros tu ρ e Q. rewrite wp_operand_unseal.
    iIntros "H" (tu' Hsub) "#M". iIntros (K Φ) "HK".
    destruct (static_ok VCo (Ecast Cptr2bool e)) eqn:Hok;
      last by iApply mwp_loop; rewrite /= Hok.
    have Hty : ty_eq (type_of (Ecast Cptr2bool e)) Tbool by apply Is_true_true.
    iApply mwp_tau; first by rewrite /= Hok. iNext.
    iApply ("H" $! tu' with "[//] M"). iIntros (v free) "_ H". iIntros (w Hw).
    destruct v; try by iDestruct (ERROR_elim with "H") as "[]".
    have <- := val_related_Vptr _ _ _ Hw.
    wp_tau. iApply ("HK" with "[] H"); last done. by iApply has_type_bool_ty.
  Qed.

  (** ** Integral conversions *)

  (** This proof does not use [OperatorMono]: [conv_int_sub_module] and
      [enum_conv_ok_sub_module] give the monotonicity. *)
  Lemma wp_operand_cast_integral : RULE (@E_rules.wp_operand_cast_integral).
  Proof.
    intros tu ρ e t Q. rewrite wp_operand_unseal.
    iIntros "H" (tu' Hsub) "#M". iIntros (K Φ) "HK".
    destruct (static_ok VCo (Ecast (Cintegral t) e)) eqn:Hok;
      last by iApply mwp_loop; rewrite /= Hok.
    move: (Hok); rewrite /static_ok => /andb_true_iff [/Is_true_true Hty /Is_true_true Hnp].
    iDestruct (observe [| tu' ⊧ σ |] with "M") as %Hmod.
    iApply mwp_tau; first by rewrite /= Hok. iNext.
    iApply ("H" $! tu' with "[//] M"). iIntros (v free) "_ H". iIntros (w Hw).
    iDestruct "H" as "[%Hen H]". iDestruct "H" as (v') "[%Hc Q]".
    have Hc' := conv_int_sub_module _ _ _ _ _ _ Hsub Hc.
    have Hen' := enum_conv_ok_sub_module _ _ _ _ _ Hsub
      (proj2 (conv_int_not_enum _ _ _ _ _ Hc)) Hen.
    iApply (mwp_pure_det _ _ (Fret (Rval v' free), K)); first done.
    { exists v'. split; last done. by exists v. }
    { move=> c' [v'' [Hv'' ->]]. suff -> : v'' = v' by done.
      apply: m_integral_det; first exact: Hv''. by exists v. }
    iNext. iApply ("HK" with "[] Q"); last done.
    iApply (has_type_ty_eq _ t); first done.
    iApply has_type_prop_has_type_noptr; first done. iPureIntro.
    by have [_ ?] := conv_int_well_typed _ _ _ _ Hmod Hc'.
  Qed.

  (** ** Conversions with floating-point types *)

  Lemma enum_conv_ok_not_enum tu from to v :
    (forall nm, drop_qualifiers to <> Tenum nm) -> enum_conv_ok tu from to v.
  Proof. rewrite /enum_conv_ok. by case: (drop_qualifiers to) => // nm /(_ nm). Qed.

  (** The step of [KFfloat]. *)
  Lemma float_ret_sound tu tu' from t v w v' free K Φ (Q : val -> FreeTemps -> epred) :
    sub_module tu tu' -> tu' ⊧ σ -> nonptr_prim_type t ->
    val_related from v w -> conv_float tu from t v v' -> enum_conv_ok tu t t v' ->
    Q v' free -∗
    (has_type v' t -∗ Q v' free -∗ WPm (Fret (Rval v' free), K) Φ) -∗
    WPm (Fret (Rval w free), KFfloat tu' from t :: K) Φ.
  Proof.
    iIntros (Hsub Hmod Hnp Hw Hc Hen) "Q HK".
    have Hc' := conv_float_sub_module _ _ _ _ _ _ Hsub Hc.
    have Hen' := enum_conv_ok_sub_module _ _ _ _ _ Hsub
      (proj2 (conv_float_not_enum _ _ _ _ _ Hc)) Hen.
    iApply (mwp_pure_det _ _ (Fret (Rval v' free), K)); first done.
    { exists v'. split; last done. by exists v. }
    { move=> c' [v'' [Hv'' ->]]. suff -> : v'' = v' by done.
      apply: m_float_det; first exact: Hv''. by exists v. }
    iNext. iApply ("HK" with "[] Q").
    iApply has_type_prop_has_type_noptr; first done. iPureIntro.
    by have [_ ?] := conv_float_well_typed _ _ _ _ Hmod Hc'.
  Qed.

  Lemma wp_operand_cast_float2bool : RULE (@E_rules.wp_operand_cast_float2bool).
  Proof.
    intros tu ρ e Q. rewrite wp_operand_unseal.
    iIntros "H" (tu' Hsub) "#M". iIntros (K Φ) "HK".
    destruct (static_ok VCo (Ecast Cfloat2bool e)) eqn:Hok;
      last by iApply mwp_loop; rewrite /= Hok.
    have Hty : ty_eq (type_of (Ecast Cfloat2bool e)) Tbool by apply Is_true_true.
    iDestruct (observe [| tu' ⊧ σ |] with "M") as %Hmod.
    iApply mwp_tau; first by rewrite /= Hok. iNext.
    iApply ("H" $! tu' with "[//] M"). iIntros (v free) "_ H". iIntros (w Hw).
    iDestruct "H" as (v') "[%Hc Q]".
    iApply (float_ret_sound tu tu' _ _ v w v' free with "Q");
      [exact Hsub|done|exact Hw|exact Hc|by apply enum_conv_ok_not_enum|].
    iIntros "T Q". iApply ("HK" with "[T] Q"); last done.
    by iApply (has_type_ty_eq _ Tbool).
  Qed.

  Lemma wp_operand_cast_float2int : RULE (@E_rules.wp_operand_cast_float2int).
  Proof.
    intros tu ρ e t Q. rewrite wp_operand_unseal.
    iIntros "H" (tu' Hsub) "#M". iIntros (K Φ) "HK".
    destruct (static_ok VCo (Ecast (Cfloat2int t) e)) eqn:Hok;
      last by iApply mwp_loop; rewrite /= Hok.
    move: (Hok); rewrite /static_ok => /andb_true_iff [/Is_true_true Hty /Is_true_true Hnp].
    iDestruct (observe [| tu' ⊧ σ |] with "M") as %Hmod.
    iApply mwp_tau; first by rewrite /= Hok. iNext.
    iApply ("H" $! tu' with "[//] M"). iIntros (v free) "_ H". iIntros (w Hw).
    iDestruct "H" as (v') "(%Hc & %Hen & Q)".
    iApply (float_ret_sound tu tu' _ _ v w v' free with "Q");
      [exact Hsub|exact Hnp|exact Hw|exact Hc|exact Hen|].
    iIntros "T Q". iApply ("HK" with "[T] Q"); last done.
    by iApply (has_type_ty_eq _ t).
  Qed.

  Lemma float_type_not_enum t nm : is_float_type t -> drop_qualifiers t <> Tenum nm.
  Proof. rewrite /is_float_type. by case: (drop_qualifiers t). Qed.

  Lemma wp_operand_cast_int2float : RULE (@E_rules.wp_operand_cast_int2float).
  Proof.
    intros tu ρ e t Q. rewrite wp_operand_unseal.
    iIntros "H" (tu' Hsub) "#M". iIntros (K Φ) "HK".
    destruct (static_ok VCo (Ecast (Cint2float t) e)) eqn:Hok;
      last by iApply mwp_loop; rewrite /= Hok.
    move: (Hok); rewrite /static_ok => /andb_true_iff [/Is_true_true Hty /Is_true_true Hfl].
    iDestruct (observe [| tu' ⊧ σ |] with "M") as %Hmod.
    iApply mwp_tau; first by rewrite /= Hok. iNext.
    iApply ("H" $! tu' with "[//] M"). iIntros (v free) "_ H". iIntros (w Hw).
    iDestruct "H" as (v') "[%Hc Q]".
    iApply (float_ret_sound tu tu' _ _ v w v' free with "Q");
      [exact Hsub|exact: is_float_type_nonptr|exact Hw|exact Hc| |].
    { apply enum_conv_ok_not_enum => nm. exact: float_type_not_enum. }
    iIntros "T Q". iApply ("HK" with "[T] Q"); last done.
    by iApply (has_type_ty_eq _ t).
  Qed.

  Lemma wp_operand_cast_float : RULE (@E_rules.wp_operand_cast_float).
  Proof.
    intros tu ρ e t Q. rewrite wp_operand_unseal.
    iIntros "H" (tu' Hsub) "#M". iIntros (K Φ) "HK".
    destruct (static_ok VCo (Ecast (Cfloat t) e)) eqn:Hok;
      last by iApply mwp_loop; rewrite /= Hok.
    move: (Hok); rewrite /static_ok => /andb_true_iff [/Is_true_true Hty /Is_true_true Hfl].
    iDestruct (observe [| tu' ⊧ σ |] with "M") as %Hmod.
    iApply mwp_tau; first by rewrite /= Hok. iNext.
    iApply ("H" $! tu' with "[//] M"). iIntros (v free) "_ H". iIntros (w Hw).
    iDestruct "H" as (v') "[%Hc Q]".
    iApply (float_ret_sound tu tu' _ _ v w v' free _ _ (fun _ _ => _) with "Q");
      [exact Hsub|exact: is_float_type_nonptr|exact Hw|exact Hc| |].
    { apply enum_conv_ok_not_enum => nm. exact: float_type_not_enum. }
    iIntros "T Q". iDestruct (has_type_has_type_prop with "T") as %Hv'.
    iApply any_nan_sound; first done. iIntros "!>" (v'' Hn Hv'').
    iApply ("HK" with "[] [Q]"); [|by iApply "Q"|done].
    iApply (has_type_ty_eq _ t); first done.
    iApply has_type_prop_has_type_noptr; first exact: is_float_type_nonptr. done.
  Qed.

  (** ** Bit casts *)

  Lemma wp_operand_cast_bitcast : RULE (@E_rules.wp_operand_cast_bitcast).
  Proof.
    intros tu ρ e t Q. rewrite wp_operand_unseal.
    iIntros "H" (tu' Hsub) "#M". iIntros (K Φ) "HK".
    destruct (static_ok VCo (Ecast (Cbitcast t) e)) eqn:Hok;
      last by iApply mwp_loop; rewrite /= Hok.
    move: (Hok); rewrite /static_ok
      => /andb_true_iff [/andb_true_iff [/Is_true_true Hty _] /Is_true_true Hp].
    iApply mwp_tau; first by rewrite /= Hok. iNext.
    iApply ("H" $! tu' with "[//] M"). iIntros (v free) "_ [T Q]". iIntros (w Hw).
    have <- := val_related_ptr_type _ _ _ Hp Hw.
    iApply ("HK" with "[T] Q"); last done.
    by iApply (has_type_ty_eq _ t).
  Qed.
  (** ** Conversions to [void] *)

  Lemma wp_operand_cast_tovoid : RULE (@E_rules.wp_operand_cast_tovoid).
  Proof.
    intros tu ρ e Q. rewrite wp_operand_unseal.
    iIntros "H" (tu' Hsub) "#M". iIntros (K Φ) "HK".
    destruct (static_ok VCo (Ecast C2void e)) eqn:Hok;
      last by iApply mwp_loop; rewrite /= Hok.
    have Hty : ty_eq (type_of (Ecast C2void e)) Tvoid by apply Is_true_true.
    iApply mwp_tau; first by rewrite /= Hok. iNext.
    iApply (discard_sound with "M H"); first done.
    iIntros (free) "Q". wp_tau.
    iApply ("HK" with "[] Q"); last done.
    iApply (has_type_ty_eq _ Tvoid); first done.
    rewrite has_type_nonptr //. iPureIntro. by apply has_type_prop_void.
  Qed.

  (** ** Null pointers *)

  (** The types [ty] for which the logic has [has_type (Vptr nullptr) ty]:
      [nullptr_t], and the pointers to a type with an alignment. *)
  Definition null_ok (ty : type) : Prop :=
    drop_qualifiers ty = Tnullptr \/
    exists ty', drop_qualifiers ty = Tptr ty' /\ is_Some (align_of ty').

  Lemma has_type_null_ok ty : null_ok ty -> ⊢ has_type (Vptr nullptr) ty.
  Proof.
    move=> Hok. iApply (has_type_ty_eq _ (drop_qualifiers ty)); first exact: ty_eq_drop_r.
    destruct Hok as [-> | (ty' & -> & [al Hal])].
    - by rewrite has_type_nullptr'.
    - rewrite has_type_ptr'. iSplit; first by iApply valid_ptr_nullptr.
      iPureIntro. exists al. split; first done. left. exists 0%N.
      split; [exact: ptr_vaddr_nullptr|exact: N.divide_0_r].
  Qed.

  (** The machine discards [e], then gives the null pointer ([KFconst]). The
      typing fact [has_type (Vptr nullptr) ty] is a premise. *)
  Lemma cast_null_sound tu ρ e ty Q :
    (⊢ has_type (Vptr nullptr) ty) ->
    wp_discard tu ρ e (Q (Vptr nullptr)) ⊢ wp_operand tu ρ (Ecast (Cnull2ptr ty) e) Q.
  Proof.
    move=> Hnull. rewrite wp_operand_unseal.
    iIntros "H" (tu' Hsub) "#M". iIntros (K Φ) "HK".
    destruct (static_ok VCo (Ecast (Cnull2ptr ty) e)) eqn:Hok;
      last by iApply mwp_loop; rewrite /= Hok.
    have Hty : ty_eq (type_of (Ecast (Cnull2ptr ty) e)) ty by apply Is_true_true.
    iApply mwp_tau; first by rewrite /= Hok. iNext.
    iApply (discard_sound with "M H"); first done.
    iIntros (free) "Q". wp_tau.
    iApply ("HK" with "[] Q"); last done.
    iApply (has_type_ty_eq _ ty); first done. iApply Hnull.
  Qed.

  (** The rule for the types of [null_ok]. *)
  Lemma wp_operand_cast_null_ok_sound tu ρ e ty Q :
    null_ok ty ->
    wp_discard tu ρ e (Q (Vptr nullptr)) ⊢ wp_operand tu ρ (Ecast (Cnull2ptr ty) e) Q.
  Proof. move=> /has_type_null_ok. apply: cast_null_sound. Qed.

  (** TODO(discrepancy): the rule gives the null pointer at each pointer
      type [ty], but the logic does not have [has_type (Vptr nullptr) ty] for
      each pointer type. [has_type_ptr'] requires [aligned_ptr_ty ty' nullptr]
      for [ty = Tptr ty'], thus [align_of ty' = Some _]. This fails for a
      pointer to an incomplete class type (for example
      <<struct S; S *p = 0;>>): no axiom gives [align_of (Tnamed S)] there. Then the result of the rule does not satisfy
      [wp_operand_well_typed]. The proof covers the types of [null_ok]
      ([wp_operand_cast_null_ok_sound]). The smallest fix to BRiCk: make
      [has_type_ptr'] accept the null pointer at each pointer type,
      [has_type (Vptr p) (Tptr ty) -|- valid_ptr p ** [| p = nullptr \/ aligned_ptr_ty ty p |]].
      (The comment of [wp_operand_cast_null] already assumes
      [has_type v Tnullptr |-- has_type v (Tptr ty)].) *)
  Lemma wp_operand_cast_null : RULE (@E_rules.wp_operand_cast_null).
  Proof.
    intros tu ρ e ty Q Hp. apply: cast_null_sound.
  Admitted.

  (** TODO(discrepancy): the same gap as [wp_operand_cast_null]. *)
  Lemma wp_operand_cast_null_int : RULE (@E_rules.wp_operand_cast_null_int).
  Proof.
    intros tu ρ e ty Q Hrep Hp. apply: cast_null_sound.
  Admitted.

  (** ** Value initialization *)

  Lemma zero_init_val_has_type tu ty v :
    tu ⊧ σ -> (forall ty', drop_qualifiers ty = Tptr ty' -> is_Some (align_of ty')) ->
    zero_init_val tu ty = Some v -> ⊢ has_type v ty.
  Proof.
    move=> Hmod Hal Hz.
    have Hv := well_typed_zero_init_val tu Hmod ty v Hz.
    destruct (nonptr_prim_type ty) eqn:Hnp.
    { iApply has_type_prop_has_type_noptr; [by rewrite Hnp|done]. }
    move: Hz Hnp. rewrite /zero_init_val /representation_type /nonptr_prim_type.
    destruct (drop_qualifiers ty) eqn:Hd; try done; move=> [<-] _.
    - iApply has_type_null_ok. right. eexists. split; first done. exact: Hal.
    - iApply has_type_null_ok. by left.
  Qed.

  (** The rule for the types without pointers to types without an
      alignment. *)
  Lemma wp_operand_implicit_init_aligned_sound tu ρ ty v Q :
    (forall ty', drop_qualifiers ty = Tptr ty' -> is_Some (align_of ty')) ->
    zero_init_val tu ty = Some v ->
    Q v FreeTemps.id ⊢ wp_operand tu ρ (Eimplicit_init ty) Q.
  Proof.
    move=> Hal Hz. rewrite wp_operand_unseal.
    iIntros "H" (tu' Hsub) "#M". iIntros (K Φ) "HK".
    destruct (static_ok VCo (Eimplicit_init ty)) eqn:Hok;
      last by iApply mwp_loop; rewrite /= Hok.
    have Hty : ty_eq (type_of (Eimplicit_init ty)) ty by apply Is_true_true.
    iDestruct (observe [| tu' ⊧ σ |] with "M") as %Hmod.
    have Hz' := zero_init_val_sub_module _ _ _ _ Hsub Hz.
    iApply mwp_tau; first by rewrite /= Hok Hz'. iNext.
    iApply ("HK" with "[] H"); last done.
    iApply (has_type_ty_eq _ ty); first done.
    iApply (zero_init_val_has_type tu'); done.
  Qed.

  (** TODO(discrepancy): the same gap as [wp_operand_cast_null]. For a
      pointer type [Tptr ty'], [zero_init_val] gives the null pointer, and the
      logic has [has_type (Vptr nullptr) (Tptr ty')] only if [ty'] has an
      alignment. The proof covers the other types
      ([wp_operand_implicit_init_aligned_sound]). *)
  Lemma wp_operand_implicit_init : RULE (@E_rules.wp_operand_implicit_init).
  Proof.
    intros tu ρ ty v Q Hz. apply: wp_operand_implicit_init_aligned_sound; last done.
  Admitted.
  (** ** Casts that do not change the value *)

  (** The machine evaluates [e] in place of [e'], with the same type up to
      qualifiers. *)
  Lemma passthrough_sound tu ρ e' e Q :
    (forall tu' ρ' K, static_ok VCo e' = true ->
       plan σ (Feval VCo tu' ρ' e', K) = Atau (Feval VCo tu' ρ' e, K)) ->
    (static_ok VCo e' = true -> ty_eq (type_of e') (type_of e)) ->
    wp_operand tu ρ e Q ⊢ wp_operand tu ρ e' Q.
  Proof.
    move=> Hplan Hty. rewrite wp_operand_unseal.
    iIntros "H" (tu' Hsub) "#M". iIntros (K Φ) "HK".
    destruct (static_ok VCo e') eqn:Hok; last by iApply mwp_loop; rewrite /= Hok.
    have {}Hty := Hty eq_refl.
    iApply mwp_tau; first exact: Hplan. iNext.
    iApply ("H" $! tu' with "[//] M"). iIntros (v free) "T Q". iIntros (w Hw).
    iApply ("HK" with "[T] Q").
    - by iApply (has_type_ty_eq _ (type_of e)).
    - iPureIntro. apply: val_related_ty_eq Hw. exact: ty_eq_sym.
  Qed.

  Lemma wp_operand_cast_user : RULE (@E_rules.wp_operand_cast_user).
  Proof.
    intros tu ρ e Q. apply: passthrough_sound.
    - move=> tu' ρ' K Hok. by rewrite /= Hok.
    - by move=> /Is_true_true.
  Qed.

  Lemma wp_operand_cast_ctor : RULE (@E_rules.wp_operand_cast_ctor).
  Proof.
    intros tu ρ t e Q. apply: passthrough_sound.
    - move=> tu' ρ' K Hok. by rewrite /= Hok.
    - by move=> /Is_true_true.
  Qed.

  Lemma wp_operand_explicit_cast : RULE (@E_rules.wp_operand_explicit_cast).
  Proof.
    intros tu ρ c t e Q. apply: passthrough_sound.
    - move=> tu' ρ' K Hok. by rewrite /= Hok.
    - by rewrite /static_ok => /Is_true_true.
  Qed.
  (** ** Conversions from glvalues to pointers *)

  Lemma reference_to_has_type_ptr ty p : reference_to ty p ⊢ has_type (Vptr p) (Tptr ty).
  Proof.
    iIntros "R". rewrite has_type_ptr'.
    by iDestruct (reference_to_elim with "R") as "(% & _ & $ & _)".
  Qed.

  Lemma aligned_ptr_ty_ty_eq t1 t2 p : ty_eq t1 t2 -> aligned_ptr_ty t1 p -> aligned_ptr_ty t2 p.
  Proof.
    move=> /ty_eq_erase Heq. rewrite aligned_ptr_ty_erase_qualifiers Heq.
    by rewrite -aligned_ptr_ty_erase_qualifiers.
  Qed.

  Lemma array_decay_has_type tp ta p :
    array_decay_ok tp ta -> reference_to ta p ⊢ has_type (Vptr p) tp.
  Proof.
    rewrite /array_decay_ok => Hok. iIntros "R".
    iApply (has_type_ty_eq _ (drop_qualifiers tp)); first exact: ty_eq_drop_r.
    iDestruct (reference_to_ty_eq _ (drop_qualifiers ta) with "R") as "R";
      first exact: ty_eq_drop_r.
    iDestruct (reference_to_elim with "R") as "(%Hal & _ & V & _)".
    destruct (drop_qualifiers tp) eqn:Hp; try done.
    rewrite has_type_ptr'. iFrame "V". iPureIntro.
    destruct (drop_qualifiers ta) eqn:Ha; try done;
      apply: (aligned_ptr_ty_ty_eq _ _ _ (ty_eq_sym _ _ Hok));
      move: Hal; rewrite /aligned_ptr_ty;
      [rewrite align_of_array|rewrite align_of_incomplete_array|rewrite align_of_variable_array];
      done.
  Qed.

  Lemma wp_operand_cast_fun2ptr_cpp : RULE (@E_rules.wp_operand_cast_fun2ptr_cpp).
  Proof.
    intros tu ρ e Q. rewrite wp_lval_unseal wp_operand_unseal.
    iIntros "H" (tu' Hsub) "#M". iIntros (K Φ) "HK".
    destruct (static_ok VCo (Ecast Cfun2ptr e)) eqn:Hok;
      last by iApply mwp_loop; rewrite /= Hok.
    have Hty : ty_eq (type_of (Ecast Cfun2ptr e)) (Tptr (type_of e)) by apply Is_true_true.
    iApply mwp_tau; first by rewrite /= Hok. iNext.
    iApply ("H" $! tu' with "[//] M"). iIntros (p free) "#R Q".
    wp_tau. iApply ("HK" with "[] Q"); last done.
    iApply (has_type_ty_eq _ _ _ Hty). by iApply reference_to_has_type_ptr.
  Qed.

  Lemma wp_operand_cast_array2ptr : RULE (@E_rules.wp_operand_cast_array2ptr).
  Proof.
    intros tu ρ e Q. rewrite wp_operand_unseal /wp_glval.
    iIntros "H" (tu' Hsub) "#M". iIntros (K Φ) "HK".
    destruct (static_ok VCo (Ecast Carray2ptr e)) eqn:Hok;
      last by iApply mwp_loop; rewrite /= Hok.
    have Hdec : array_decay_ok (type_of (Ecast Carray2ptr e)) (type_of e)
      by apply Is_true_true.
    destruct (valcat_of e) eqn:Hvc.
    - rewrite wp_lval_unseal. iApply mwp_tau; first by rewrite /= Hok /glval_cat Hvc.
      iNext. iApply ("H" $! tu' with "[//] M"). iIntros (p free) "#R Q".
      wp_tau. iApply ("HK" with "[] Q"); last done. by iApply array_decay_has_type.
    - iApply mwp_loop. by rewrite /= Hok /glval_cat Hvc.
    - rewrite wp_xval_unseal. iApply mwp_tau; first by rewrite /= Hok /glval_cat Hvc.
      iNext. iApply ("H" $! tu' with "[//] M"). iIntros (p free) "#R Q".
      wp_tau. iApply ("HK" with "[] Q"); last done. by iApply array_decay_has_type.
  Qed.
  (** ** Conversions between pointers to base and derived classes *)

  Lemma val_related_unptr ty ety v w :
    unptr ty = Some ety -> val_related ty v w -> v = w.
  Proof.
    rewrite /unptr => Hu. apply: val_related_ptr_type.
    rewrite /is_ptr_type. by destruct (drop_qualifiers ty).
  Qed.

  (** The step of [KFoffset]. The typing fact for the null pointer is a
      premise. *)
  Lemma offset_ret_sound e' p w off free K Φ (Q : val -> FreeTemps -> epred) ty :
    ty_eq (type_of e') (Tptr ty) -> Vptr p = w ->
    (⊢ has_type (Vptr nullptr) (Tptr ty)) ->
    (if bool_decide (p = nullptr) then Q (Vptr nullptr) free
     else has_type (Vptr (p ,, off)) (Tptr ty) ** Q (Vptr (p ,, off)) free) -∗
    (∀ v free, has_type v (type_of e') -∗ Q v free -∗
       ∀ w, [| val_related (type_of e') v w |] -∗ WPm (Fret (Rval w free), K) Φ) -∗
    WPm (Fret (Rval w free), KFoffset off :: K) Φ.
  Proof.
    iIntros (Hty <- Hnull) "H HK". wp_tau.
    case_bool_decide.
    - iApply ("HK" with "[] H"); last done.
      iApply (has_type_ty_eq _ _ _ Hty). iApply Hnull.
    - iDestruct "H" as "[T Q]". iApply ("HK" with "[T] Q"); last done.
      by iApply (has_type_ty_eq _ _ _ Hty).
  Qed.

  (** The rule with the typing fact for the null pointer as a premise. *)
  Lemma cast_derived2base_sound tu ρ e ty path Q :
    (⊢ has_type (Vptr nullptr) (Tptr ty)) ->
    match drop_qualifiers <$> unptr (type_of e), drop_qualifiers ty with
    | Some (Tnamed derived) , Tnamed base =>
        match derived_to_base_ty derived (path ++ [Tnamed base]) with
        | Some off =>
          wp_operand tu ρ e (fun v free =>
            match v with
            | Vptr addr =>
                if bool_decide (addr = nullptr) then Q (Vptr nullptr) free
                else
                  let addr' := addr ,, off in
                  has_type (Vptr addr') (Tptr ty) ** Q (Vptr addr') free
            | _ => False
            end)
        | _ => False
        end
    | _, _ => False
    end
    ⊢ wp_operand tu ρ (Ecast (Cderived2base path (Tptr ty)) e) Q.
  Proof.
    move=> Hnull. rewrite wp_operand_unseal.
    iIntros "H" (tu' Hsub) "#M". iIntros (K Φ) "HK".
    destruct (static_ok VCo (Ecast (Cderived2base path (Tptr ty)) e)) eqn:Hok;
      last by iApply mwp_loop; rewrite /= Hok.
    have Hty : ty_eq (type_of (Ecast (Cderived2base path (Tptr ty)) e)) (Tptr ty)
      by apply Is_true_true.
    destruct (drop_qualifiers <$> unptr (type_of e)) as [[]|] eqn:Hu;
      try by iExFalso; iExact "H".
    have [ety Hu'] : exists ety, unptr (type_of e) = Some ety.
    { move: Hu. case: (unptr _) => //. by eauto. }
    destruct (drop_qualifiers ty) eqn:Hb; try by iExFalso; iExact "H".
    destruct (derived_to_base_ty _ _) as [off|] eqn:Hoff; last by iExFalso; iExact "H".
    iApply mwp_tau; first by rewrite /= Hok Hu Hb Hoff. iNext.
    iApply ("H" $! tu' with "[//] M"). iIntros (v free) "_ H". iIntros (w Hw).
    destruct v; try by iExFalso; iExact "H".
    iApply (offset_ret_sound with "H HK"); [done|exact: val_related_unptr Hu' Hw|done].
  Qed.

  Lemma cast_base2derived_sound tu ρ e ty path Q :
    (⊢ has_type (Vptr nullptr) (Tptr ty)) ->
    match drop_qualifiers <$> unptr (type_of e), drop_qualifiers ty with
    | Some (Tnamed base), Tnamed derived =>
        match base_to_derived_ty derived (path ++ [Tnamed base]) with
        | Some off =>
           wp_operand tu ρ e (fun v free =>
             match v with
             | Vptr addr =>
                 if bool_decide (addr = nullptr) then Q (Vptr nullptr) free
                 else
                   let addr' := addr ,, off in
                   has_type (Vptr addr') (Tptr ty) ** Q (Vptr addr') free
             | _ => False
             end)
        | _ => False
        end
    | _, _ => False
    end
    ⊢ wp_operand tu ρ (Ecast (Cbase2derived path (Tptr ty)) e) Q.
  Proof.
    move=> Hnull. rewrite wp_operand_unseal.
    iIntros "H" (tu' Hsub) "#M". iIntros (K Φ) "HK".
    destruct (static_ok VCo (Ecast (Cbase2derived path (Tptr ty)) e)) eqn:Hok;
      last by iApply mwp_loop; rewrite /= Hok.
    have Hty : ty_eq (type_of (Ecast (Cbase2derived path (Tptr ty)) e)) (Tptr ty)
      by apply Is_true_true.
    destruct (drop_qualifiers <$> unptr (type_of e)) as [[]|] eqn:Hu;
      try by iExFalso; iExact "H".
    have [ety Hu'] : exists ety, unptr (type_of e) = Some ety.
    { move: Hu. case: (unptr _) => //. by eauto. }
    destruct (drop_qualifiers ty) eqn:Hb; try by iExFalso; iExact "H".
    destruct (base_to_derived_ty _ _) as [off|] eqn:Hoff; last by iExFalso; iExact "H".
    iApply mwp_tau; first by rewrite /= Hok Hu Hb Hoff. iNext.
    iApply ("H" $! tu' with "[//] M"). iIntros (v free) "_ H". iIntros (w Hw).
    destruct v; try by iExFalso; iExact "H".
    iApply (offset_ret_sound with "H HK"); [done|exact: val_related_unptr Hu' Hw|done].
  Qed.

  (** TODO(discrepancy): the same gap as [wp_operand_cast_null]. A null
      operand gives the null pointer at [Tptr ty], and the logic has
      [has_type (Vptr nullptr) (Tptr ty)] only if [ty] has an alignment
      ([align_of_named] needs the layout of the class in [σ]). The proof
      covers the classes with an alignment ([cast_derived2base_sound] with
      [has_type_null_ok]). *)
  (** ** Conversions to a virtual base
      The machine does not model virtual bases: it loops on
      [Cderived2vbase]. *)
  Lemma wp_lval_cast_derived2vbase : RULE (@E_rules.wp_lval_cast_derived2vbase).
  Proof.
    intros. rewrite wp_lval_unseal. iIntros "_" (tu' Hsub) "_". iIntros (K Φ) "_".
    iApply mwp_loop. by rewrite /=.
  Qed.

  Lemma wp_xval_cast_derived2vbase : RULE (@E_rules.wp_xval_cast_derived2vbase).
  Proof.
    intros. rewrite wp_xval_unseal. iIntros "_" (tu' Hsub) "_". iIntros (K Φ) "_".
    iApply mwp_loop. by rewrite /=.
  Qed.

  Lemma wp_operand_cast_derived2vbase : RULE (@E_rules.wp_operand_cast_derived2vbase).
  Proof.
    intros. rewrite wp_operand_unseal. iIntros "_" (tu' Hsub) "_". iIntros (K Φ) "_".
    iApply mwp_loop. by rewrite /=.
  Qed.

  Lemma wp_operand_cast_derived2base : RULE (@E_rules.wp_operand_cast_derived2base).
  Proof.
    intros tu ρ e ty path Q. apply: cast_derived2base_sound.
  Admitted.

  (** TODO(discrepancy): the same gap as [wp_operand_cast_derived2base]. *)
  Lemma wp_operand_cast_base2derived : RULE (@E_rules.wp_operand_cast_base2derived).
  Proof.
    intros tu ρ e ty path Q. apply: cast_base2derived_sound.
  Admitted.
  (** ** Null member pointers *)

  (** The rule with the typing fact for the null member pointer as a
      premise. *)
  Lemma cast_null2memberptr_sound tu ρ cls e ty Q :
    (⊢ has_type (Vmember_ptr cls None) (Tmember_pointer (Tnamed cls) ty)) ->
    wp_discard tu ρ e (Q (Vmember_ptr cls None))
    ⊢ wp_operand tu ρ (Ecast (Cnull2memberptr (Tmember_pointer (Tnamed cls) ty)) e) Q.
  Proof.
    move=> Hnull. rewrite wp_operand_unseal.
    iIntros "H" (tu' Hsub) "#M". iIntros (K Φ) "HK".
    destruct (static_ok VCo (Ecast (Cnull2memberptr (Tmember_pointer (Tnamed cls) ty)) e))
      eqn:Hok; last by iApply mwp_loop; rewrite /= Hok.
    have Hty : ty_eq (type_of (Ecast (Cnull2memberptr (Tmember_pointer (Tnamed cls) ty)) e))
      (Tmember_pointer (Tnamed cls) ty) by apply Is_true_true.
    iApply mwp_tau; first by rewrite /= Hok. iNext.
    iApply (discard_sound with "M H"); first done.
    iIntros (free) "Q". wp_tau.
    iApply ("HK" with "[] Q"); last done.
    iApply (has_type_ty_eq _ _ _ Hty). iApply Hnull.
  Qed.

  (** TODO(discrepancy): BRiCk has no typing law for member pointer values:
      no axiom gives [has_type (Vmember_ptr cls None) (Tmember_pointer
      (Tnamed cls) ty)] (nor [has_type_prop]). Thus, the result of the rule
      does not satisfy [wp_operand_well_typed] in the model. The smallest fix
      to BRiCk: an axiom [has_type_member_ptr_null : |-- has_type
      (Vmember_ptr cls None) (Tmember_pointer (Tnamed cls) ty)] (or the rule
      gives [has_type] of the result to [Q]). The machine part is
      [cast_null2memberptr_sound]. *)
  Lemma wp_operand_cast_null2memberptr : RULE (@E_rules.wp_operand_cast_null2memberptr).
  Proof.
    intros tu ρ cls e ty Q. apply: cast_null2memberptr_sound.
  Admitted.
  (** ** Builtin functions *)

  Lemma wp_operand_cast_builtin2fun_cpp : RULE (@E_rules.wp_operand_cast_builtin2fun_cpp).
  Proof.
    intros tu ρ cc ar ret args g Q ty e. rewrite wp_lval_unseal wp_operand_unseal.
    iIntros "H" (tu' Hsub) "#M". iIntros (K Φ) "HK".
    destruct (static_ok VCo (Ecast (Cbuiltin2fun (Tptr ty)) e)) eqn:Hok;
      last by iApply mwp_loop; rewrite /= Hok.
    have Hty : ty_eq (type_of (Ecast (Cbuiltin2fun (Tptr ty)) e)) (Tptr ty)
      by apply Is_true_true.
    iApply mwp_tau; first by rewrite /= Hok. iNext.
    iApply ("H" $! tu' with "[//] M"). iIntros (p free) "#R Q".
    wp_tau. iApply ("HK" with "[] Q"); last done.
    iApply (has_type_ty_eq _ _ _ Hty). rewrite has_type_ptr'.
    iDestruct (reference_to_elim with "R") as "(_ & _ & $ & _)". iPureIntro.
    exists 1%N. split; [exact: align_of_function|exact: aligned_ptr_min].
  Qed.
End with_cpp.

End expr_cast_sound_F.
