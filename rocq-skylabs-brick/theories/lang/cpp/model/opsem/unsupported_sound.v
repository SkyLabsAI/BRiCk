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


  Lemma wp_operand_member_call_sound : RULE (@wp_operand_member_call).
  Proof. intros; rewrite wp_operand_unseal. iIntros "_" (tu' Hsub) "#M". iIntros (K Φ) "HK". iApply mwp_loop. done. Qed.

  Lemma wp_operand_operator_call_sound : RULE (@wp_operand_operator_call).
  Proof. intros; rewrite wp_operand_unseal. iIntros "_" (tu' Hsub) "#M". iIntros (K Φ) "HK". iApply mwp_loop. done. Qed.

  Lemma wp_operand_cast_dynamic_ptr_sound : RULE (@wp_operand_cast_dynamic_ptr).
  Proof. intros; rewrite wp_operand_unseal. iIntros "_" (tu' Hsub) "#M". iIntros (K Φ) "HK". iApply mwp_loop. done. Qed.

  Lemma wp_operand_cast_dynamic_void_sound : RULE (@wp_operand_cast_dynamic_void).
  Proof. intros; rewrite wp_operand_unseal. iIntros "_" (tu' Hsub) "#M". iIntros (K Φ) "HK". iApply mwp_loop. done. Qed.

  Lemma wp_operand_int2ptr_sound : RULE (@wp_operand_int2ptr).
  Proof. intros; rewrite wp_operand_unseal. iIntros "_" (tu' Hsub) "#M". iIntros (K Φ) "HK". iApply mwp_loop. done. Qed.

  Lemma wp_operand_ptr2int_sound : RULE (@wp_operand_ptr2int).
  Proof. intros; rewrite wp_operand_unseal. iIntros "_" (tu' Hsub) "#M". iIntros (K Φ) "HK". iApply mwp_loop. done. Qed.

  Lemma wp_operand_condition2_sound : RULE (@wp_operand_condition2).
  Proof. intros; rewrite wp_operand_unseal. iIntros "_" (tu' Hsub) "#M". iIntros (K Φ) "HK". iApply mwp_loop. done. Qed.

  Lemma wp_operand_global_member_sound : RULE (@wp_operand_global_member).
  Proof. intros; rewrite wp_operand_unseal. iIntros "_" (tu' Hsub) "#M". iIntros (K Φ) "HK". iApply mwp_loop. done. Qed.

  Lemma wp_operand_initlist_default_sound : RULE (@wp_operand_initlist_default).
  Proof. intros; rewrite wp_operand_unseal. iIntros "_" (tu' Hsub) "#M". iIntros (K Φ) "HK". iApply mwp_loop. done. Qed.

  Lemma wp_operand_initlist_prim_sound : RULE (@wp_operand_initlist_prim).
  Proof. intros; rewrite wp_operand_unseal. iIntros "_" (tu' Hsub) "#M". iIntros (K Φ) "HK". iApply mwp_loop. done. Qed.

  Lemma wp_operand_member_ignore_sound : RULE (@wp_operand_member_ignore).
  Proof. intros; rewrite wp_operand_unseal. iIntros "_" (tu' Hsub) "#M". iIntros (K Φ) "HK". iApply mwp_loop. done. Qed.

  Lemma wp_operand_pseudo_destructor_sound : RULE (@wp_operand_pseudo_destructor).
  Proof. intros; rewrite wp_operand_unseal. iIntros "_" (tu' Hsub) "#M". iIntros (K Φ) "HK". iApply mwp_loop. done. Qed.

  Lemma wp_operand_pseudo_destructor_arrow_sound : RULE (@wp_operand_pseudo_destructor_arrow).
  Proof. intros; rewrite wp_operand_unseal. iIntros "_" (tu' Hsub) "#M". iIntros (K Φ) "HK". iApply mwp_loop. done. Qed.

  Lemma wp_operand_this_sound : RULE (@wp_operand_this).
  Proof. intros; rewrite wp_operand_unseal. iIntros "_" (tu' Hsub) "#M". iIntros (K Φ) "HK". iApply mwp_loop. done. Qed.

  Lemma wp_operand_arrayloop_index_sound : RULE (@wp_operand_arrayloop_index).
  Proof. intros; rewrite wp_operand_unseal. iIntros "_" (tu' Hsub) "#M". iIntros (K Φ) "HK". iApply mwp_loop. done. Qed.

  Lemma wp_lval_member_call_sound : RULE (@wp_lval_member_call).
  Proof. intros; rewrite wp_lval_unseal. iIntros "_" (tu' Hsub) "#M". iIntros (K Φ) "HK". iApply mwp_loop. done. Qed.

  Lemma wp_lval_operator_call_sound : RULE (@wp_lval_operator_call).
  Proof. intros; rewrite wp_lval_unseal. iIntros "_" (tu' Hsub) "#M". iIntros (K Φ) "HK". iApply mwp_loop. done. Qed.

  Lemma wp_lval_cast_base2derived_sound : RULE (@wp_lval_cast_base2derived).
  Proof. intros; rewrite wp_lval_unseal. iIntros "_" (tu' Hsub) "#M". iIntros (K Φ) "HK". iApply mwp_loop. done. Qed.

  Lemma wp_lval_cast_derived2base_sound : RULE (@wp_lval_cast_derived2base).
  Proof. intros; rewrite wp_lval_unseal. iIntros "_" (tu' Hsub) "#M". iIntros (K Φ) "HK". iApply mwp_loop. done. Qed.

  Lemma wp_lval_cast_dynamic_ref_sound : RULE (@wp_lval_cast_dynamic_ref).
  Proof. intros; rewrite wp_lval_unseal. iIntros "_" (tu' Hsub) "#M". iIntros (K Φ) "HK". iApply mwp_loop. done. Qed.

  Lemma wp_lval_condition2_sound : RULE (@wp_lval_condition2).
  Proof. intros; rewrite wp_lval_unseal. iIntros "_" (tu' Hsub) "#M". iIntros (K Φ) "HK". iApply mwp_loop. done. Qed.

  Lemma wp_lval_explicit_cast_sound : RULE (@wp_lval_explicit_cast).
  Proof. intros; rewrite wp_lval_unseal. iIntros "_" (tu' Hsub) "#M". iIntros (K Φ) "HK". iApply mwp_loop. done. Qed.

  Lemma wp_lval_member_sound : RULE (@wp_lval_member).
  Proof. intros; rewrite wp_lval_unseal. iIntros "_" (tu' Hsub) "#M". iIntros (K Φ) "HK". iApply mwp_loop. done. Qed.

  Lemma wp_lval_member_ignore_sound : RULE (@wp_lval_member_ignore).
  Proof. intros; rewrite wp_lval_unseal. iIntros "_" (tu' Hsub) "#M". iIntros (K Φ) "HK". iApply mwp_loop. done. Qed.

  Lemma wp_lval_opaque_ref_sound : RULE (@wp_lval_opaque_ref).
  Proof. intros; rewrite wp_lval_unseal. iIntros "_" (tu' Hsub) "#M". iIntros (K Φ) "HK". iApply mwp_loop. done. Qed.

  Lemma wp_lval_string_sound : RULE (@wp_lval_string).
  Proof. intros; rewrite wp_lval_unseal. iIntros "_" (tu' Hsub) "#M". iIntros (K Φ) "HK". iApply mwp_loop. done. Qed.

  Lemma wp_lval_subscript_sound : RULE (@wp_lval_subscript).
  Proof. intros; rewrite wp_lval_unseal. iIntros "_" (tu' Hsub) "#M". iIntros (K Φ) "HK". iApply mwp_loop. done. Qed.

  Lemma wp_lval_temp_sound : RULE (@wp_lval_temp).
  Proof. intros; rewrite wp_lval_unseal. iIntros "_" (tu' Hsub) "#M". iIntros (K Φ) "HK". iApply mwp_loop. done. Qed.

  Lemma wp_xval_member_call_sound : RULE (@wp_xval_member_call).
  Proof. intros; rewrite wp_xval_unseal. iIntros "_" (tu' Hsub) "#M". iIntros (K Φ) "HK". iApply mwp_loop. done. Qed.

  Lemma wp_xval_operator_call_sound : RULE (@wp_xval_operator_call).
  Proof. intros; rewrite wp_xval_unseal. iIntros "_" (tu' Hsub) "#M". iIntros (K Φ) "HK". iApply mwp_loop. done. Qed.

  Lemma wp_xval_cast_base2derived_sound : RULE (@wp_xval_cast_base2derived).
  Proof. intros; rewrite wp_xval_unseal. iIntros "_" (tu' Hsub) "#M". iIntros (K Φ) "HK". iApply mwp_loop. done. Qed.

  Lemma wp_xval_cast_derived2base_sound : RULE (@wp_xval_cast_derived2base).
  Proof. intros; rewrite wp_xval_unseal. iIntros "_" (tu' Hsub) "#M". iIntros (K Φ) "HK". iApply mwp_loop. done. Qed.

  Lemma wp_xval_cast_dynamic_ref_sound : RULE (@wp_xval_cast_dynamic_ref).
  Proof. intros; rewrite wp_xval_unseal. iIntros "_" (tu' Hsub) "#M". iIntros (K Φ) "HK". iApply mwp_loop. done. Qed.

  Lemma wp_xval_condition2_sound : RULE (@wp_xval_condition2).
  Proof. intros; rewrite wp_xval_unseal. iIntros "_" (tu' Hsub) "#M". iIntros (K Φ) "HK". iApply mwp_loop. done. Qed.

  Lemma wp_xval_explicit_cast_sound : RULE (@wp_xval_explicit_cast).
  Proof. intros; rewrite wp_xval_unseal. iIntros "_" (tu' Hsub) "#M". iIntros (K Φ) "HK". iApply mwp_loop. done. Qed.

  Lemma wp_xval_member_sound : RULE (@wp_xval_member).
  Proof. intros; rewrite wp_xval_unseal. iIntros "_" (tu' Hsub) "#M". iIntros (K Φ) "HK". iApply mwp_loop. done. Qed.

  Lemma wp_xval_member_ignore_sound : RULE (@wp_xval_member_ignore).
  Proof. intros; rewrite wp_xval_unseal. iIntros "_" (tu' Hsub) "#M". iIntros (K Φ) "HK". iApply mwp_loop. done. Qed.

  Lemma wp_xval_opaque_ref_sound : RULE (@wp_xval_opaque_ref).
  Proof. intros; rewrite wp_xval_unseal. iIntros "_" (tu' Hsub) "#M". iIntros (K Φ) "HK". iApply mwp_loop. done. Qed.

  Lemma wp_xval_subscript_sound : RULE (@wp_xval_subscript).
  Proof. intros; rewrite wp_xval_unseal. iIntros "_" (tu' Hsub) "#M". iIntros (K Φ) "HK". iApply mwp_loop. done. Qed.

  Lemma wp_xval_temp_sound : RULE (@wp_xval_temp).
  Proof. intros; rewrite wp_xval_unseal. iIntros "_" (tu' Hsub) "#M". iIntros (K Φ) "HK". iApply mwp_loop. done. Qed.

  Lemma wp_operand_cast_l2r_bitfield_sound : RULE (@wp_operand_cast_l2r_bitfield).
  Proof. intros; rewrite wp_operand_unseal. iIntros "_" (tu' Hsub) "#M". iIntros (K Φ) "HK". iApply mwp_loop. done. Qed.

  Lemma wp_operand_postinc_bitfield_sound : RULE (@wp_operand_postinc_bitfield).
  Proof. intros; rewrite wp_operand_unseal. iIntros "_" (tu' Hsub) "#M". iIntros (K Φ) "HK". iApply mwp_loop. done. Qed.

  Lemma wp_operand_postdec_bitfield_sound : RULE (@wp_operand_postdec_bitfield).
  Proof. intros; rewrite wp_operand_unseal. iIntros "_" (tu' Hsub) "#M". iIntros (K Φ) "HK". iApply mwp_loop. done. Qed.

  Lemma wp_operand_new_sound : RULE (@wp_operand_new).
  Proof. intros; rewrite wp_operand_unseal. iIntros "_" (tu' Hsub) "#M". iIntros (K Φ) "HK". iApply mwp_loop. done. Qed.

  Lemma wp_operand_non_allocating_new_sound : RULE (@wp_operand_non_allocating_new).
  Proof. intros; rewrite wp_operand_unseal. iIntros "_" (tu' Hsub) "#M". iIntros (K Φ) "HK". iApply mwp_loop. done. Qed.

  Lemma wp_operand_array_new_sound : RULE (@wp_operand_array_new).
  Proof. intros; rewrite wp_operand_unseal. iIntros "_" (tu' Hsub) "#M". iIntros (K Φ) "HK". iApply mwp_loop. done. Qed.

  Lemma wp_operand_delete_sound : RULE (@wp_operand_delete).
  Proof. intros; rewrite wp_operand_unseal. iIntros "_" (tu' Hsub) "#M". iIntros (K Φ) "HK". iApply mwp_loop. done. Qed.

  Lemma wp_operand_array_delete_sound : RULE (@wp_operand_array_delete).
  Proof. intros; rewrite wp_operand_unseal. iIntros "_" (tu' Hsub) "#M". iIntros (K Φ) "HK". iApply mwp_loop. done. Qed.

  Lemma wp_operand_atomic_sound : RULE (@wp_operand_atomic).
  Proof. intros; rewrite wp_operand_unseal. iIntros "_" (tu' Hsub) "#M". iIntros (K Φ) "HK". iApply mwp_loop. done. Qed.

  Lemma wp_lval_typeid_type_sound : RULE (@wp_lval_typeid_type).
  Proof. intros; rewrite wp_lval_unseal. iIntros "_" (tu' Hsub) "#M". iIntros (K Φ) "HK". iApply mwp_loop. done. Qed.

  Lemma wp_lval_typeid_expr_sound : RULE (@wp_lval_typeid_expr).
  Proof. intros; rewrite wp_lval_unseal. iIntros "_" (tu' Hsub) "#M". iIntros (K Φ) "HK". iApply mwp_loop. done. Qed.

End with_cpp.
