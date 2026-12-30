(*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)
Require Import skylabs.iris.extra.proofmode.proofmode.
Require Import skylabs.lang.cpp.cpp.
Require Import skylabs.lang.cpp.logic.builtins.
Require Import skylabs.lang.cpp.parser.plugin.cpp2v.

(** * Builtin functions

    The rules for builtin functions apply to the declarations that cpp2v
    prints. *)

cpp.prog source flags "-std=c++20" prog cpp:{{
  int *addressof_int(int &x) { return __builtin_addressof(x); }
  constexpr int constant_evaluated() { return __builtin_is_constant_evaluated() ? 13 : 17; }
}}.

Section rules.
  Context `{Σ : cpp_logic} {σ : genv}.

  (** <<__builtin_addressof>> returns the address that its reference argument
      holds. *)
  Lemma wp_func_addressof f (arg p : ptr) q Q :
    source.(symbols) !! "__builtin_addressof"%cpp_name = Some (Ofunction f) ->
    arg |-> primR (Tref Tvoid) q (Vref p) **
    (Forall res : ptr, arg |-> primR (Tref Tvoid) q (Vref p) -*
       res |-> primR (Tptr Tvoid) 1$m (Vptr p) -* Q res)
    |-- wp_func source f [arg] Q.
  Proof.
    vm_compute (_ !! _). intros [= <-]. rewrite wp_func.unlock /= /wp_builtin_func /=.
    iIntros "[A Q] !>". iExists (Vref p). iSplit; first by iFrame "A".
    iApply wp_addressof. iIntros (res) "R". iApply ("Q" with "A R").
  Qed.

  (** <<__builtin_is_constant_evaluated>> returns <<true>> or <<false>>, and the
      caller must accept both. *)
  Lemma wp_func_is_constant_evaluated f Q :
    source.(symbols) !! "__builtin_is_constant_evaluated"%cpp_name = Some (Ofunction f) ->
    (Forall (b : bool) (res : ptr), res |-> primR Tbool 1$m (Vbool b) -* Q res)
    |-- wp_func source f [] Q.
  Proof.
    vm_compute (_ !! _). intros [= <-]. rewrite wp_func.unlock /= /wp_builtin_func /=.
    iIntros "Q !>". iApply wp_is_constant_evaluated. iIntros (b res) "R".
    iApply ("Q" with "R").
  Qed.
End rules.
