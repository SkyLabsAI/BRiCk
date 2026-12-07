(*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)

(** * Soundness of the rules for initialization and bit-fields

The machine loops on [Finit] and on [Floop] (class-type initialization and
bit-fields are not supported). Each rule below holds vacuously. *)

Require Import skylabs.iris.extra.proofmode.proofmode.

Require Import skylabs.lang.cpp.logic.
Require Import skylabs.lang.cpp.model.opsem.sound_base.

#[local] Set Printing Coercions.

Section with_cpp.
  Context {thread_info : biIndex} {Σ : gFunctors} {CL : cpp_logic thread_info Σ}.
  Context {σ : genv} {MM : MachineMem} {SI : StateInterp σ}.
  Context {MD : MachineDet} {OM : OperatorMono} {WM : WpModel}.

  #[local] Set Default Proof Using "WM".

  (** The statement of the axiom [ax] of BRiCk. *)
  #[local] Notation RULE ax :=
    ltac:(let T := type of (ax thread_info Σ CL σ) in exact T) (only parsing).

  (** Close a goal [wp_init ...] with the loop of the machine. *)
  #[local] Ltac init_loop :=
    intros; rewrite wp_init_unseal; iIntros "_"; iIntros (tu' Hsub) "#M"; iIntros (ty' Hty K Φ) "HK";
    iApply mwp_loop; done.

  #[local] Ltac bf_loop :=
    intros; rewrite wp_bitfield_glval_unseal; iIntros "_" (K Φ); iApply mwp_loop; done.

  Lemma wp_init_string_sound : RULE (@wp_init_string).
  Proof. init_loop. Qed.

  Lemma wp_init_binop_spaceship_sound : RULE (@wp_init_binop_spaceship).
  Proof. init_loop. Qed.

  Lemma wp_init_comma_sound : RULE (@wp_init_comma).
  Proof. init_loop. Qed.

  Lemma wp_init_cast_noop_sound : RULE (@wp_init_cast_noop).
  Proof. init_loop. Qed.

  Lemma wp_init_cast_user_sound : RULE (@wp_init_cast_user).
  Proof. init_loop. Qed.

  Lemma wp_init_cast_ctor_sound : RULE (@wp_init_cast_ctor).
  Proof. init_loop. Qed.

  Lemma wp_init_explicit_cast_sound : RULE (@wp_init_explicit_cast).
  Proof. init_loop. Qed.

  Lemma wp_init_condition_sound : RULE (@wp_init_condition).
  Proof. init_loop. Qed.

  Lemma wp_init_implicit_sound : RULE (@wp_init_implicit).
  Proof. init_loop. Qed.

  Lemma wp_init_call_sound : RULE (@wp_init_call).
  Proof. init_loop. Qed.

  Lemma wp_init_member_call_sound : RULE (@wp_init_member_call).
  Proof. init_loop. Qed.

  Lemma wp_init_operator_call_sound : RULE (@wp_init_operator_call).
  Proof. init_loop. Qed.

  Lemma wp_init_clean_sound : RULE (@wp_init_clean).
  Proof. init_loop. Qed.

  Lemma wp_init_constructor_sound : RULE (@wp_init_constructor).
  Proof. init_loop. Qed.

  Lemma wp_init_inherited_constructor_sound : RULE (@wp_init_inherited_constructor).
  Proof. init_loop. Qed.

  Lemma wp_init_lambda_sound : RULE (@wp_init_lambda).
  Proof. init_loop. Qed.

  (* [wp_init_initlist_array_sound], [wp_init_implicit_init_array_sound] and
     [wp_init_initlist_struct_sound] are in [array_sound.v]. *)

  (** This rule stays vacuous: the initializer is an [Econstructor], and
      [plan_init] loops on it. Clang emits it only for arrays of class
      type, and the machine does not support class objects. *)
  Lemma wp_init_default_array_sound : RULE (@wp_init_default_array).
  Proof. init_loop. Qed.

  Lemma wp_init_initlist_union_sound : RULE (@wp_init_initlist_union).
  Proof. init_loop. Qed.

  Lemma wp_init_initlist_std_sound : RULE (@wp_init_initlist_std).
  Proof. init_loop. Qed.

  Lemma wp_init_arrayloop_init_sound : RULE (@wp_init_arrayloop_init).
  Proof. init_loop. Qed.

  Lemma wp_init_condition2_sound : RULE (@wp_init_condition2).
  Proof. init_loop. Qed.

  Lemma wp_init_initlist_std_scalar_sound : RULE (@wp_init_initlist_std_scalar).
  Proof. init_loop. Qed.

  Lemma wp_bitfield_glval_member_sound : RULE (@wp_bitfield_glval_member).
  Proof. bf_loop. Qed.

  Lemma wp_bitfield_glval_glvalue_sound : RULE (@wp_bitfield_glval_glvalue).
  Proof. bf_loop. Qed.

  Lemma wp_bitfield_glval_clean_sound : RULE (@wp_bitfield_glval_clean).
  Proof. bf_loop. Qed.

  Lemma wp_bitfield_glval_comma_sound : RULE (@wp_bitfield_glval_comma).
  Proof. bf_loop. Qed.

  Lemma wp_bitfield_glval_condition_sound : RULE (@wp_bitfield_glval_condition).
  Proof. bf_loop. Qed.

  Lemma wp_bitfield_glval_assign_sound : RULE (@wp_bitfield_glval_assign).
  Proof. bf_loop. Qed.

  Lemma wp_bitfield_glval_bop_assign_sound : RULE (@wp_bitfield_glval_bop_assign).
  Proof. bf_loop. Qed.

  Lemma wp_bitfield_glval_preinc_sound : RULE (@wp_bitfield_glval_preinc).
  Proof. bf_loop. Qed.

  Lemma wp_bitfield_glval_predec_sound : RULE (@wp_bitfield_glval_predec).
  Proof. bf_loop. Qed.

End with_cpp.
