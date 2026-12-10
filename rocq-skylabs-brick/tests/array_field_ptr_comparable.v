(*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)
Require Import skylabs.prelude.base.
Require Import skylabs.iris.extra.proofmode.proofmode.
Require Import skylabs.lang.cpp.syntax.
Require Import skylabs.lang.cpp.notations.
Require Import skylabs.lang.cpp.code_notations.
Require Import skylabs.lang.cpp.logic.
Require Import skylabs.lang.cpp.logic.operator.

Section comparison_regressions.
  Context `{Σ : cpp_logic} {σ : genv}.

  Example array_field_comparable_same_idx (p : ptr) (ty : type) (f : field)
      (i : Z) (sz : N) (z : Z) :
    size_of σ ty = Some sz -> (0 < sz)%N ->
    eval_offset σ (o_field σ f) = Some z ->
    valid_ptr (p .[ ty ! i ]) ∗
    valid_ptr (p .[ ty ! i ] ,, o_field σ f)
    ⊢ ptr_comparable (p .[ ty ! i ] ,, o_field σ f)
        (p .[ ty ! i ] ,, o_field σ f) true.
  Proof.
    intros Hsz Hpos Hz. iIntros "(#Vi & #Vf)".
    have H := array_field_ptr_comparable_idx p ty f i i sz z Hsz Hpos Hz.
    rewrite bool_decide_eq_true_2 // in H.
    iApply H. iFrame "Vi Vf".
  Qed.

  Example array_field_comparable_diff_idx (p : ptr) (ty : type) (f : field)
      (i j : Z) (sz : N) (z : Z) :
    size_of σ ty = Some sz -> (0 < sz)%N ->
    eval_offset σ (o_field σ f) = Some z ->
    i <> j ->
    valid_ptr (p .[ ty ! i ]) ∗ valid_ptr (p .[ ty ! j ]) ∗
    valid_ptr (p .[ ty ! i ] ,, o_field σ f) ∗
    valid_ptr (p .[ ty ! j ] ,, o_field σ f)
    ⊢ ptr_comparable (p .[ ty ! i ] ,, o_field σ f)
        (p .[ ty ! j ] ,, o_field σ f) false.
  Proof.
    intros Hsz Hpos Hz Hne. iIntros "H".
    have H := array_field_ptr_comparable_idx p ty f i j sz z Hsz Hpos Hz.
    rewrite bool_decide_eq_false_2 // in H.
    by iApply H.
  Qed.

  Example array_field_comparable_ptr_eq (p : ptr) (ty : type) (f : field)
      (i j : Z) (sz : N) (z : Z) :
    size_of σ ty = Some sz -> (0 < sz)%N ->
    eval_offset σ (o_field σ f) = Some z ->
    valid_ptr (p .[ ty ! i ]) ∗ valid_ptr (p .[ ty ! j ]) ∗
    valid_ptr (p .[ ty ! i ] ,, o_field σ f) ∗
    valid_ptr (p .[ ty ! j ] ,, o_field σ f)
    ⊢ ptr_comparable (p .[ ty ! i ] ,, o_field σ f)
        (p .[ ty ! j ] ,, o_field σ f)
        (bool_decide (p .[ ty ! i ] ,, o_field σ f = p .[ ty ! j ] ,, o_field σ f)).
  Proof.
    intros Hsz Hpos Hz.
    exact: (array_field_ptr_comparable_eq p ty f i j sz z Hsz Hpos Hz).
  Qed.

  Example offsets_comparable_distinct (base : ptr) :
    valid_ptr base ∗
    valid_ptr (base ,, o_sub σ Tulong 0) ∗
    valid_ptr (base ,, o_sub σ Tulong 1)
    ⊢ ptr_comparable (base ,, o_sub σ Tulong 0)
        (base ,, o_sub σ Tulong 1) false.
  Proof.
    have H0 : eval_offset σ (o_sub σ Tulong 0) = Some 0%Z.
    { exact: (eval_o_sub' (ty:=Tulong) (i:=0) 8 (size_of_int _ _)). }
    have H1 : eval_offset σ (o_sub σ Tulong 1) = Some 8%Z.
    { exact: (eval_o_sub' (ty:=Tulong) (i:=1) 8 (size_of_int _ _)). }
    exact: (offsets_ptr_comparable_neq base _ _ 0 8 H0 H1 ltac:(lia)).
  Qed.
End comparison_regressions.
