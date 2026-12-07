(*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)

(** * Soundness of the structural rules of the weakest preconditions

Each lemma of this file has the statement of an axiom of [logic/wp.v]
(module [WPE]). *)

Require Import skylabs.iris.extra.proofmode.proofmode.

Require Import skylabs.lang.cpp.logic.
Require Import skylabs.lang.cpp.model.opsem.sound_base.

#[local] Set Printing Coercions.

Section with_cpp.
  Context {thread_info : biIndex} {Σ : gFunctors} {CL : cpp_logic thread_info Σ}.
  Context {σ : genv} {MM : MachineMem} {SI : StateInterp σ} {WM : WpModel}.

  #[local] Set Default Proof Using "WM".

  (** The statement of the axiom [ax] of BRiCk. *)
  #[local] Notation RULE ax :=
    ltac:(let T := type of (ax thread_info Σ CL σ) in exact T) (only parsing).

  (** ** [wp_lval] *)

  Lemma wp_lval_shift_sound : RULE (@wp_lval_shift).
  Proof. intros. rewrite wp_lval_unseal. apply wp_glval_m_shift. Qed.

  Lemma wp_lval_well_typed_sound : RULE (@wp_lval_well_typed).
  Proof. intros. rewrite wp_lval_unseal. apply wp_glval_m_well_typed. Qed.

  Lemma wp_lval_models_sound : RULE (@wp_lval_models).
  Proof. intros. rewrite wp_lval_unseal. apply wp_glval_m_models. Qed.

  Lemma wp_lval_frame_sound : forall tu1 tu2 ρ e k1 k2,
    sub_module tu1 tu2 ->
    (∀ v f, k1 v f -∗ k2 v f) ⊢ wp_lval tu1 ρ e k1 -∗ wp_lval tu2 ρ e k2.
  Proof. intros. rewrite wp_lval_unseal. exact: wp_glval_m_frame. Qed.

  (** ** [wp_xval] *)

  Lemma wp_xval_shift_sound : RULE (@wp_xval_shift).
  Proof. intros. rewrite wp_xval_unseal. apply wp_glval_m_shift. Qed.

  Lemma wp_xval_well_typed_sound : RULE (@wp_xval_well_typed).
  Proof. intros. rewrite wp_xval_unseal. apply wp_glval_m_well_typed. Qed.

  Lemma wp_xval_models_sound : RULE (@wp_xval_models).
  Proof. intros. rewrite wp_xval_unseal. apply wp_glval_m_models. Qed.

  Lemma wp_xval_frame_sound : forall tu1 tu2 ρ e k1 k2,
    sub_module tu1 tu2 ->
    (∀ v f, k1 v f -∗ k2 v f) ⊢ wp_xval tu1 ρ e k1 -∗ wp_xval tu2 ρ e k2.
  Proof. intros. rewrite wp_xval_unseal. exact: wp_glval_m_frame. Qed.

  (** ** [wp_bitfield_glval]

  Bit-fields are not supported. Thus, each of these rules holds because the
  model is the weakest precondition of a loop. *)

  Lemma wp_bitfield_glval_shift_sound : RULE (@wp_bitfield_glval_shift).
  Proof.
    intros. rewrite wp_bitfield_glval_unseal. iIntros "_".
    iApply wp_bitfield_glval_m_intro.
  Qed.

  Lemma wp_bitfield_glval_models_sound : RULE (@wp_bitfield_glval_models).
  Proof.
    intros. rewrite wp_bitfield_glval_unseal. iIntros "_".
    iApply wp_bitfield_glval_m_intro.
  Qed.

  Lemma wp_bitfield_glval_frame_sound : forall tu1 tu2 ρ e k1 k2,
    sub_module tu1 tu2 ->
    (∀ v f, k1 v f -∗ k2 v f)
    ⊢ wp_bitfield_glval tu1 ρ e k1 -∗ wp_bitfield_glval tu2 ρ e k2.
  Proof.
    intros. rewrite wp_bitfield_glval_unseal. iIntros "_ _".
    iApply wp_bitfield_glval_m_intro.
  Qed.

  (** ** [wp_init] *)

  Lemma wp_init_shift_sound : RULE (@wp_init_shift).
  Proof. intros. rewrite wp_init_unseal. apply wp_init_m_shift. Qed.

  Lemma wp_init_models_sound : RULE (@wp_init_models).
  Proof. intros. rewrite wp_init_unseal. apply wp_init_m_models. Qed.

  Lemma wp_init_well_typed_sound : RULE (@wp_init_well_typed).
  Proof. intros. rewrite wp_init_unseal. apply wp_init_m_well_typed. Qed.

  Lemma wp_init_frame_sound : forall tu1 tu2 ρ ty p e k1 k2,
    sub_module tu1 tu2 ->
    (∀ fs, k1 fs -∗ k2 fs) ⊢ wp_init tu1 ρ ty p e k1 -∗ wp_init tu2 ρ ty p e k2.
  Proof. intros. rewrite wp_init_unseal. exact: wp_init_m_frame. Qed.

  Lemma wp_init_type_equiv_sound : forall tu ρ ty1 ty2 p e Q,
    ty1 ≡ ty2 -> wp_init tu ρ ty1 p e Q ⊣⊢ wp_init tu ρ ty2 p e Q.
  Proof. intros. rewrite wp_init_unseal. exact: wp_init_m_type_equiv. Qed.

  (** ** [wp_operand] *)

  Lemma wp_operand_shift_sound : RULE (@wp_operand_shift).
  Proof. intros. rewrite wp_operand_unseal. apply wp_operand_m_shift. Qed.

  Lemma wp_operand_models_sound : RULE (@wp_operand_models).
  Proof. intros. rewrite wp_operand_unseal. apply wp_operand_m_models. Qed.

  Lemma wp_operand_frame_sound : forall tu1 tu2 ρ e k1 k2,
    sub_module tu1 tu2 ->
    (∀ v f, k1 v f -∗ k2 v f) ⊢ wp_operand tu1 ρ e k1 -∗ wp_operand tu2 ρ e k2.
  Proof. intros. rewrite wp_operand_unseal. exact: wp_operand_m_frame. Qed.

  Lemma wp_operand_well_typed_sound : RULE (@wp_operand_well_typed).
  Proof. intros. rewrite wp_operand_unseal. apply wp_operand_m_well_typed. Qed.

  (** ** [wp] *)

  Lemma wp_ne_sound n : Proper (eq ==> eq ==> eq ==> dist n ==> dist n) (@wp _ _ _ σ).
  Proof. rewrite wp_unseal. apply _. Qed.

  Lemma wp_shift_sound : forall tu ρ s Q,
    (|={⊤}=> wp tu ρ s (|={⊤}=> Q)) ⊢ wp tu ρ s Q.
  Proof. intros. rewrite wp_unseal. apply wp_m_shift. Qed.

  Lemma wp_models_sound : forall tu ρ s Q,
    (denoteModule tu -∗ wp tu ρ s Q) ⊢ wp tu ρ s Q.
  Proof. intros. rewrite wp_unseal. apply wp_m_models. Qed.

  Lemma wp_frame_sound : RULE (@wp_frame).
  Proof. intros. rewrite wp_unseal. exact: wp_m_frame. Qed.

  (** ** [wp_fptr] *)

  Lemma wp_fptr_ne_sound ft addr ls n :
    Proper (pointwise_relation _ (dist n) ==> dist n) (@wp_fptr _ _ _ σ ft addr ls).
  Proof. rewrite wp_fptr_unseal. apply _. Qed.

  Lemma wp_fptr_complete_type_sound : RULE (@wp_fptr_complete_type).
  Proof. intros. rewrite wp_fptr_unseal. apply wp_fptr_m_complete_type. Qed.

  Lemma wp_fptr_frame_fupd_sound : RULE (@wp_fptr_frame_fupd).
  Proof. intros. rewrite wp_fptr_unseal. apply wp_fptr_m_frame_fupd. Qed.

  Lemma wp_fptr_fupd_sound : RULE (@wp_fptr_fupd).
  Proof. intros. rewrite wp_fptr_unseal. apply wp_fptr_m_fupd. Qed.

  Lemma fupd_spec_sound : RULE (@fupd_spec).
  Proof. intros. rewrite wp_fptr_unseal. apply wp_fptr_m_fupd_spec. Qed.
  (** The statements of the lemmas above agree with the axioms of BRiCk. *)
  Goal RULE (@wp_lval_frame). Proof. exact: wp_lval_frame_sound. Qed.
  Goal RULE (@wp_xval_frame). Proof. exact: wp_xval_frame_sound. Qed.
  Goal RULE (@wp_bitfield_glval_frame). Proof. exact: wp_bitfield_glval_frame_sound. Qed.
  Goal RULE (@wp_init_frame). Proof. exact: wp_init_frame_sound. Qed.
  Goal RULE (@wp_init_type_equiv). Proof. exact: wp_init_type_equiv_sound. Qed.
  Goal RULE (@wp_operand_frame). Proof. exact: wp_operand_frame_sound. Qed.
  Goal RULE (@wp_ne). Proof. exact: wp_ne_sound. Qed.
  Goal RULE (@wp_shift). Proof. exact: wp_shift_sound. Qed.
  Goal RULE (@wp_models). Proof. exact: wp_models_sound. Qed.
  Goal RULE (@wp_fptr_ne). Proof. exact: wp_fptr_ne_sound. Qed.

End with_cpp.
