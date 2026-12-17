(*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)

(** * Soundness of the rules for unsupported forms

The machine does not support the forms of this file. It loops on them
([Aloop]). Thus, each rule holds vacuously ([mwp_loop]).

The axiom [end_provides_storage] of [EXPR_RULES] is not about a form of the
machine. It has no proof here: the lemma is admitted. *)

Require Import skylabs.iris.extra.proofmode.proofmode.

Require Import skylabs.lang.cpp.logic.
Require Import skylabs.lang.cpp.model.opsem.sound_base.

Module Type unsupported_sound_F (Import Mem : OPSEM_MEM) (Import Env : OPSEM_ENV Mem).
Import Env.WPE Env.const Env.builtins Env.cptr Env.destroy Env.initializers Env.call Env.func Env.atomics Env.E Env.S Env.E__newdelete Env.E__bitfield.

#[local] Set Printing Coercions.

Section with_cpp.
  Context {thread_info : biIndex} {Σ : gFunctors} {CL : cpp_logic thread_info Σ}.
  Context {σ : genv}.


  #[local] Notation RULE ax :=
    ltac:(let T := type of (ax thread_info Σ CL σ) in exact T) (only parsing).


  Lemma wp_operand_int2ptr : RULE (@E_rules.wp_operand_int2ptr).
  Proof. intros; rewrite wp_operand_unseal. iIntros "_" (tu' Hsub) "#M". iIntros (K Φ) "HK". iApply mwp_loop. done. Qed.

  Lemma wp_operand_ptr2int : RULE (@E_rules.wp_operand_ptr2int).
  Proof. intros; rewrite wp_operand_unseal. iIntros "_" (tu' Hsub) "#M". iIntros (K Φ) "HK". iApply mwp_loop. done. Qed.

  (** The derived rule [wp_operand_ptr2int_abi] of [EXPR_RULES]. *)
  Lemma wp_operand_ptr2int_abi : RULE (@E_rules.wp_operand_ptr2int_abi).
  Proof. intros tu ρ info HA. destruct HA as [<-]. exact: wp_operand_ptr2int. Qed.

  Lemma wp_operand_global_member : RULE (@E_rules.wp_operand_global_member).
  Proof. intros; rewrite wp_operand_unseal. iIntros "_" (tu' Hsub) "#M". iIntros (K Φ) "HK". iApply mwp_loop. done. Qed.

  Lemma wp_operand_arrayloop_index : RULE (@E_rules.wp_operand_arrayloop_index).
  Proof. intros; rewrite wp_operand_unseal. iIntros "_" (tu' Hsub) "#M". iIntros (K Φ) "HK". iApply mwp_loop. done. Qed.

  Lemma wp_lval_string : RULE (@E_rules.wp_lval_string).
  Proof. intros; rewrite wp_lval_unseal. iIntros "_" (tu' Hsub) "#M". iIntros (K Φ) "HK". iApply mwp_loop. done. Qed.

  Lemma wp_operand_array_new : RULE (@E__newdelete.wp_operand_array_new).
  Proof. intros; rewrite wp_operand_unseal. iIntros "_" (tu' Hsub) "#M". iIntros (K Φ) "HK". iApply mwp_loop. done. Qed.

  Lemma wp_operand_delete : RULE (@E__newdelete.wp_operand_delete).
  Proof. intros; rewrite wp_operand_unseal. iIntros "_" (tu' Hsub) "#M". iIntros (K Φ) "HK". iApply mwp_loop. done. Qed.

  Lemma wp_operand_array_delete : RULE (@E__newdelete.wp_operand_array_delete).
  Proof. intros; rewrite wp_operand_unseal. iIntros "_" (tu' Hsub) "#M". iIntros (K Φ) "HK". iApply mwp_loop. done. Qed.

  Lemma end_provides_storage : RULE (@E_rules.end_provides_storage).
  Proof.
    (* TODO: a memory axiom, out of scope of the model. *)
  Admitted.

End with_cpp.

End unsupported_sound_F.
