(*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)

(** * Soundness of the rules for [wp_builtin] and [wp_atom]

The machine does not support the builtin functions and the atomic operations.
The model of [wp_builtin] and [wp_atom] is [True]. Thus each rule holds. *)

Require Import skylabs.iris.extra.proofmode.proofmode.

Require Import skylabs.lang.cpp.logic.
Require Import skylabs.lang.cpp.logic.builtins.
Require Import skylabs.lang.cpp.logic.atomics.
Require Import skylabs.lang.cpp.model.opsem.sound_base.

#[local] Set Printing Coercions.

Section with_cpp.
  Context {thread_info : biIndex} {Σ : gFunctors} {CL : cpp_logic thread_info Σ}.
  Context {σ : genv} {MM : MachineMem} {SI : StateInterp σ}.
  Context {WM : WpModel}.

  #[local] Set Default Proof Using "WM".

  #[local] Ltac builtin_triv :=
    intros; rewrite wp_builtin_unseal /wp_builtin_m; by iIntros.
  #[local] Ltac atom_triv :=
    intros; rewrite wp_atom_unseal /wp_atom_m; by iIntros.

  Lemma wp_builtin_frame_sound :
    ltac:(let T := type of (@wp_builtin_frame thread_info Σ CL σ) in exact T).
  Proof. builtin_triv. Qed.

  Lemma wp_builtin_shift_sound :
    ltac:(let T := type of (@wp_builtin_shift thread_info Σ CL σ) in exact T).
  Proof. builtin_triv. Qed.

  Lemma wp_expect_sound :
    ltac:(let T := type of (@wp_expect thread_info Σ CL σ) in exact T).
  Proof. builtin_triv. Qed.

  Lemma wp_move_sound :
    ltac:(let T := type of (@wp_move thread_info Σ CL σ) in exact T).
  Proof. builtin_triv. Qed.

  Lemma wp_forward_sound :
    ltac:(let T := type of (@wp_forward thread_info Σ CL σ) in exact T).
  Proof. builtin_triv. Qed.

  Lemma wp_ffs_sound :
    ltac:(let T := type of (@wp_ffs thread_info Σ CL σ) in exact T).
  Proof. builtin_triv. Qed.

  Lemma wp_ffsl_sound :
    ltac:(let T := type of (@wp_ffsl thread_info Σ CL σ) in exact T).
  Proof. builtin_triv. Qed.

  Lemma wp_ffsll_sound :
    ltac:(let T := type of (@wp_ffsll thread_info Σ CL σ) in exact T).
  Proof. builtin_triv. Qed.

  Lemma wp_ctz_sound :
    ltac:(let T := type of (@wp_ctz thread_info Σ CL σ) in exact T).
  Proof. builtin_triv. Qed.

  Lemma wp_ctzl_sound :
    ltac:(let T := type of (@wp_ctzl thread_info Σ CL σ) in exact T).
  Proof. builtin_triv. Qed.

  Lemma wp_ctzll_sound :
    ltac:(let T := type of (@wp_ctzll thread_info Σ CL σ) in exact T).
  Proof. builtin_triv. Qed.

  Lemma wp_clz_sound :
    ltac:(let T := type of (@wp_clz thread_info Σ CL σ) in exact T).
  Proof. builtin_triv. Qed.

  Lemma wp_clzl_sound :
    ltac:(let T := type of (@wp_clzl thread_info Σ CL σ) in exact T).
  Proof. builtin_triv. Qed.

  Lemma wp_clzll_sound :
    ltac:(let T := type of (@wp_clzll thread_info Σ CL σ) in exact T).
  Proof. builtin_triv. Qed.

  Lemma wp_bswap16_sound :
    ltac:(let T := type of (@wp_bswap16 thread_info Σ CL σ) in exact T).
  Proof. builtin_triv. Qed.

  Lemma wp_bswap32_sound :
    ltac:(let T := type of (@wp_bswap32 thread_info Σ CL σ) in exact T).
  Proof. builtin_triv. Qed.

  Lemma wp_bswap64_sound :
    ltac:(let T := type of (@wp_bswap64 thread_info Σ CL σ) in exact T).
  Proof. builtin_triv. Qed.

  Lemma wp_bswap128_sound :
    ltac:(let T := type of (@wp_bswap128 thread_info Σ CL σ) in exact T).
  Proof. builtin_triv. Qed.

  Lemma wp_launder_sound :
    ltac:(let T := type of (@wp_launder thread_info Σ CL σ) in exact T).
  Proof. builtin_triv. Qed.

  Lemma wp_atom_load_cst_sound :
    ltac:(let T := type of (@wp_atom_load_cst thread_info Σ CL σ) in exact T).
  Proof. atom_triv. Qed.

  Lemma wp_atom_store_cst_sound :
    ltac:(let T := type of (@wp_atom_store_cst thread_info Σ CL σ) in exact T).
  Proof. atom_triv. Qed.

  Lemma wp_atom_exchange_n_cst_sound :
    ltac:(let T := type of (@wp_atom_exchange_n_cst thread_info Σ CL σ) in exact T).
  Proof. atom_triv. Qed.

  Lemma wp_atom_exchange_cst_sound :
    ltac:(let T := type of (@wp_atom_exchange_cst thread_info Σ CL σ) in exact T).
  Proof. atom_triv. Qed.

  Lemma wp_atom_compare_exchange_n_cst_sound :
    ltac:(let T := type of (@wp_atom_compare_exchange_n_cst thread_info Σ CL σ) in exact T).
  Proof. atom_triv. Qed.

  Lemma wp_atom_compare_exchange_n_cst_bool_sound :
    ltac:(let T := type of (@wp_atom_compare_exchange_n_cst_bool thread_info Σ CL σ) in exact T).
  Proof. atom_triv. Qed.

  Lemma wp_atom_compare_exchange_n_cst_weak_sound :
    ltac:(let T := type of (@wp_atom_compare_exchange_n_cst_weak thread_info Σ CL σ) in exact T).
  Proof. atom_triv. Qed.

  Lemma wp_atom_compare_exchange_n_cst_weak_bool_sound :
    ltac:(let T := type of (@wp_atom_compare_exchange_n_cst_weak_bool thread_info Σ CL σ) in exact T).
  Proof. atom_triv. Qed.

  Lemma wp_atom_compare_exchange_cst_sound :
    ltac:(let T := type of (@wp_atom_compare_exchange_cst thread_info Σ CL σ) in exact T).
  Proof. atom_triv. Qed.

  Lemma wp_atom_compare_exchange_cst_weak_sound :
    ltac:(let T := type of (@wp_atom_compare_exchange_cst_weak thread_info Σ CL σ) in exact T).
  Proof. atom_triv. Qed.

  Lemma wp_atom_fetch_add_cst_sound :
    ltac:(let T := type of (@wp_atom_fetch_add_cst thread_info Σ CL σ) in exact T).
  Proof. atom_triv. Qed.

  Lemma wp_atom_fetch_sub_cst_sound :
    ltac:(let T := type of (@wp_atom_fetch_sub_cst thread_info Σ CL σ) in exact T).
  Proof. atom_triv. Qed.

  Lemma wp_atom_fetch_and_cst_sound :
    ltac:(let T := type of (@wp_atom_fetch_and_cst thread_info Σ CL σ) in exact T).
  Proof. atom_triv. Qed.

  Lemma wp_atom_fetch_xor_cst_sound :
    ltac:(let T := type of (@wp_atom_fetch_xor_cst thread_info Σ CL σ) in exact T).
  Proof. atom_triv. Qed.

  Lemma wp_atom_fetch_or_cst_sound :
    ltac:(let T := type of (@wp_atom_fetch_or_cst thread_info Σ CL σ) in exact T).
  Proof. atom_triv. Qed.

  Lemma wp_atom_fetch_nand_cst_sound :
    ltac:(let T := type of (@wp_atom_fetch_nand_cst thread_info Σ CL σ) in exact T).
  Proof. atom_triv. Qed.

  Lemma wp_atom_add_fetch_cst_sound :
    ltac:(let T := type of (@wp_atom_add_fetch_cst thread_info Σ CL σ) in exact T).
  Proof. atom_triv. Qed.

  Lemma wp_atom_sub_fetch_cst_sound :
    ltac:(let T := type of (@wp_atom_sub_fetch_cst thread_info Σ CL σ) in exact T).
  Proof. atom_triv. Qed.

  Lemma wp_atom_and_fetch_cst_sound :
    ltac:(let T := type of (@wp_atom_and_fetch_cst thread_info Σ CL σ) in exact T).
  Proof. atom_triv. Qed.

  Lemma wp_atom_xor_fetch_cst_sound :
    ltac:(let T := type of (@wp_atom_xor_fetch_cst thread_info Σ CL σ) in exact T).
  Proof. atom_triv. Qed.

  Lemma wp_atom_or_fetch_cst_sound :
    ltac:(let T := type of (@wp_atom_or_fetch_cst thread_info Σ CL σ) in exact T).
  Proof. atom_triv. Qed.

  Lemma wp_atom_nand_fetch_cst_sound :
    ltac:(let T := type of (@wp_atom_nand_fetch_cst thread_info Σ CL σ) in exact T).
  Proof. atom_triv. Qed.

End with_cpp.
