(*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)

(** * Soundness of the rules for initialization

The machine loops on [Finit] for the forms of this file. Each rule below
holds vacuously. The rules for bit-fields are in [bitfield_sound.v]. *)

Require Import skylabs.iris.extra.proofmode.proofmode.

Require Import skylabs.lang.cpp.logic.
Require Import skylabs.lang.cpp.model.opsem.sound_base.

Module Type init_sound_F (Import Mem : OPSEM_MEM) (Import Env : OPSEM_ENV Mem).
Import Env.WPE Env.const Env.builtins Env.cptr Env.destroy Env.initializers Env.call Env.func Env.atomics Env.E Env.S Env.E__newdelete Env.E__bitfield.

#[local] Set Printing Coercions.

Section with_cpp.
  Context {thread_info : biIndex} {Σ : gFunctors} {CL : cpp_logic thread_info Σ}.
  Context {σ : genv}.


  (** The statement of the axiom [ax] of BRiCk. *)
  #[local] Notation RULE ax :=
    ltac:(let T := type of (ax thread_info Σ CL σ) in exact T) (only parsing).

  (** Close a goal [wp_init ...] with the loop of the machine. *)
  #[local] Ltac init_loop :=
    intros; rewrite wp_init_unseal; iIntros "_"; iIntros (tu' Hsub) "#M"; iIntros (ty' Hty K Φ) "HK";
    iApply mwp_loop; done.

  Lemma wp_init_string : RULE (@E_rules.wp_init_string).
  Proof. init_loop. Qed.

  Lemma wp_init_binop_spaceship : RULE (@E_rules.wp_init_binop_spaceship).
  Proof. init_loop. Qed.

  Lemma wp_init_cast_noop : RULE (@E_rules.wp_init_cast_noop).
  Proof. init_loop. Qed.

  Lemma wp_init_cast_user : RULE (@E_rules.wp_init_cast_user).
  Proof. init_loop. Qed.

  Lemma wp_init_cast_ctor : RULE (@E_rules.wp_init_cast_ctor).
  Proof. init_loop. Qed.

  Lemma wp_init_implicit : RULE (@E_rules.wp_init_implicit).
  Proof. init_loop. Qed.

  (* [wp_init_call] is in [class_call_sound.v]. *)

  (* [wp_init_member_call] and [wp_init_operator_call] are in
     [class_call_sound.v]. *)

  (* [wp_init_clean] is in [class_call_sound.v]. *)

  (* [wp_init_constructor] is in [ctor_sound.v]. *)

  Lemma wp_init_inherited_constructor : RULE (@E_rules.wp_init_inherited_constructor).
  Proof. init_loop. Qed.

  Lemma wp_init_lambda : RULE (@E_rules.wp_init_lambda).
  Proof. init_loop. Qed.

  (* [wp_init_initlist_array], [wp_init_implicit_init_array] and
     [wp_init_initlist_struct] are in [array_sound.v]. *)

  (* [wp_init_default_array] is in [ctor_sound.v]. *)

  Lemma wp_init_initlist_union : RULE (@E_rules.wp_init_initlist_union).
  Proof. init_loop. Qed.

  Lemma wp_init_initlist_std : RULE (@E_rules.wp_init_initlist_std).
  Proof. init_loop. Qed.

  Lemma wp_init_arrayloop_init : RULE (@E_rules.wp_init_arrayloop_init).
  Proof. init_loop. Qed.

  (** The derived rule [wp_init_arrayloop_init_abi] of [EXPR_RULES]. *)
  Lemma wp_init_arrayloop_init_abi : RULE (@E_rules.wp_init_arrayloop_init_abi).
  Proof. intros tu info HA. destruct HA as [<-]. exact: wp_init_arrayloop_init. Qed.

  Lemma wp_init_condition2 : RULE (@E_rules.wp_init_condition2).
  Proof. init_loop. Qed.

  Lemma wp_init_initlist_std_scalar : RULE (@E_rules.wp_init_initlist_std_scalar).
  Proof. init_loop. Qed.

End with_cpp.

End init_sound_F.
