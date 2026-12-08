(*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)

(** * Soundness of the rules for unsupported forms

The machine does not support the forms of this file. It loops on them
([Aloop]). Thus, each rule holds vacuously ([mwp_loop]). *)

Require Import skylabs.iris.extra.proofmode.proofmode.

Require Import skylabs.lang.cpp.logic.
Require Import skylabs.lang.cpp.model.opsem.sound_base.

#[local] Set Printing Coercions.

Section with_cpp.
  Context {thread_info : biIndex} {Σ : gFunctors} {CL : cpp_logic thread_info Σ}.
  Context {σ : genv} {MM : MachineMem} {SI : StateInterp σ}.
  Context {MD : MachineDet} {OM : OperatorMono} {WM : WpModel}.

  #[local] Set Default Proof Using "WM".

  #[local] Notation RULE ax :=
    ltac:(let T := type of (ax thread_info Σ CL σ) in exact T) (only parsing).


  Lemma wp_operand_int2ptr_sound : RULE (@wp_operand_int2ptr).
  Proof. intros; rewrite wp_operand_unseal. iIntros "_" (tu' Hsub) "#M". iIntros (K Φ) "HK". iApply mwp_loop. done. Qed.

  Lemma wp_operand_ptr2int_sound : RULE (@wp_operand_ptr2int).
  Proof. intros; rewrite wp_operand_unseal. iIntros "_" (tu' Hsub) "#M". iIntros (K Φ) "HK". iApply mwp_loop. done. Qed.

  Lemma wp_operand_global_member_sound : RULE (@wp_operand_global_member).
  Proof. intros; rewrite wp_operand_unseal. iIntros "_" (tu' Hsub) "#M". iIntros (K Φ) "HK". iApply mwp_loop. done. Qed.

  Lemma wp_operand_arrayloop_index_sound : RULE (@wp_operand_arrayloop_index).
  Proof. intros; rewrite wp_operand_unseal. iIntros "_" (tu' Hsub) "#M". iIntros (K Φ) "HK". iApply mwp_loop. done. Qed.

  Lemma wp_lval_string_sound : RULE (@wp_lval_string).
  Proof. intros; rewrite wp_lval_unseal. iIntros "_" (tu' Hsub) "#M". iIntros (K Φ) "HK". iApply mwp_loop. done. Qed.

  Lemma wp_operand_array_new_sound : RULE (@wp_operand_array_new).
  Proof. intros; rewrite wp_operand_unseal. iIntros "_" (tu' Hsub) "#M". iIntros (K Φ) "HK". iApply mwp_loop. done. Qed.

  Lemma wp_operand_delete_sound : RULE (@wp_operand_delete).
  Proof. intros; rewrite wp_operand_unseal. iIntros "_" (tu' Hsub) "#M". iIntros (K Φ) "HK". iApply mwp_loop. done. Qed.

  Lemma wp_operand_array_delete_sound : RULE (@wp_operand_array_delete).
  Proof. intros; rewrite wp_operand_unseal. iIntros "_" (tu' Hsub) "#M". iIntros (K Φ) "HK". iApply mwp_loop. done. Qed.

End with_cpp.
