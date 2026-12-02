(*
 * Copyright (c) 2023 BlueRock Security, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)

Require Import skylabs.lang.cpp.logic.heap_pred.prelude.
Require Import skylabs.lang.cpp.logic.heap_pred.valid.
Require Import skylabs.lang.cpp.logic.heap_pred.live.
Require Import skylabs.lang.cpp.logic.heap_pred.null.

#[local] Set Printing Coercions.
Implicit Types (σ : genv) (p : ptr) (o : offset).

mlock
Definition structR `{Σ : cpp_logic} {σ : genv} (cls : globname) (q : cQp.t) : Rep :=
  as_Rep (fun p => struct_padding p cls q).

mlock
Definition unionR `{Σ : cpp_logic} {σ : genv} (cls : globname) (q : cQp.t) (i : option nat) : Rep :=
  as_Rep (fun p => union_padding p cls q i).

Section aggregate.
  Context `{Σ : cpp_logic} {σ : genv}.
  Variable cls : globname.

  #[global] Instance structR_fractional : CFractional (structR cls).
  Proof. rewrite structR.unlock; eapply as_Rep_cfractional => ?; eapply struct_padding_fractional. Qed.
  #[global] Instance structR_cfractional_eta : CFractional (fun q => structR cls q).
  Proof.  apply structR_fractional. Qed.

  #[global] Instance structR_timeless : Timeless2 structR.
  Proof. rewrite structR.unlock; apply _. Qed.
  #[global] Instance structR_frac_valid : CFracValid0 (structR cls).
  Proof. rewrite structR.unlock. constructor. intros; apply as_Rep_only_provable_observe. refine _. Qed.
  #[global] Instance structR_frac_valid_eta : CFracValid0 (fun q => structR cls q).
  Proof. apply structR_frac_valid. Qed.

  #[global] Instance structR_as_fractional : AsCFractional0 (structR cls).
  Proof. solve_as_cfrac. Qed.

  #[global] Instance union_fractional : CFractional1 (unionR cls).
  Proof. rewrite unionR.unlock; intros; eapply as_Rep_cfractional => ?; eapply union_padding_fractional. Qed.
  #[global] Instance union_timeless : Timeless3 unionR.
  Proof. rewrite unionR.unlock; apply _. Qed.
  #[global] Instance union_frac_valid : CFracValid1 (unionR cls).
  Proof. rewrite unionR.unlock. constructor. intros; apply as_Rep_only_provable_observe. refine _. Qed.

  #[global] Instance union_as_fractional : AsCFractional1 (unionR cls).
  Proof. solve_as_cfrac. Qed.

  #[global] Instance structR_type_ptr_observe : forall q cls, Observe (type_ptrR (Tnamed cls)) (structR cls q).
  Proof.
    intros; eapply observe_at; intros.
    rewrite _at_type_ptrR structR.unlock _at_as_Rep. refine _.
  Qed.
  #[global] Instance structR_strict_valid_observe q : Observe svalidR (structR cls q).
  Proof. rewrite -type_ptrR_svalidR; apply _. Qed.
  #[global] Instance structR_valid_observe q : Observe validR (structR cls q).
  Proof. rewrite -svalidR_validR; apply _. Qed.

  #[global] Instance structR_nonnull q : Observe nonnullR (structR cls q).
  Proof.
    iIntros "H".
    iDestruct (observe (type_ptrR _) with "H") as "#T".
    iApply (observe with "T").
  Qed.


  #[global] Instance unionR_type_ptr_observe : forall q i, Observe (type_ptrR (Tnamed cls)) (unionR cls q i).
  Proof.
    intros; eapply observe_at; intros.
    rewrite _at_type_ptrR unionR.unlock _at_as_Rep. refine _.
  Qed.
  #[global] Instance unionR_strict_valid_observe q i : Observe svalidR (unionR cls q i).
  Proof. rewrite -type_ptrR_svalidR; apply _. Qed.
  #[global] Instance unionR_valid_observe q i : Observe validR (unionR cls q i).
  Proof. rewrite -svalidR_validR; apply _. Qed.

  #[global] Instance unionR_nonnull q i : Observe nonnullR (unionR cls q i).
  Proof.
    iIntros "H".
    iDestruct (observe (type_ptrR _) with "H") as "#T".
    iApply (observe with "T").
  Qed.

  #[global] Instance unionR_agree q q' i i' :
      Observe2 [| i = i' |] (unionR cls q i) (unionR cls q' i').
  Proof. rewrite unionR.unlock. eapply observe_2_at.
         intros; rewrite _at_only_provable !_at_as_Rep. refine _.
  Qed.

  (** Liveness, from [struct_padding_live] and [union_padding_live]. *)
  #[global] Instance structR_live_rep q : LiveRep (structR cls q).
  Proof. rewrite structR.unlock. apply as_Rep_live_rep => p. apply struct_padding_live. Qed.
  #[global] Instance unionR_live_rep q i : LiveRep (unionR cls q i).
  Proof. rewrite unionR.unlock. apply as_Rep_live_rep => p. apply union_padding_live. Qed.

End aggregate.

(** * Borrowing the padding of a class object

[BorrowStructR cls R] states that [R] holds a fraction of the padding of a
[cls] object at the same pointer, and gives it back. Padding is held only
while the object is fully constructed, so this is evidence that the object
is alive, not only its allocation ([LiveRep]). A rule for a member call can
ask for [∃ q, p |-> structR cls q ** (p |-> structR cls q -* Q)].

There is no [_offsetR] instance: the padding must be at the object itself,
not at a subobject. There is no [//\\] instance: a borrow from a
conjunction cannot give back both sides. [LiveRep] follows by
[borrow_structR_live_rep]; this is not an instance, because [cls] does not
occur in [LiveRep R]. *)
Class BorrowStructR `{Σ : cpp_logic} {σ : genv} (cls : globname) (R : Rep) : Prop :=
  borrow_structR : R ⊢ ∃ q, structR cls q ** (structR cls q -* R).
#[global] Hint Mode BorrowStructR - - - - + ! : typeclass_instances.
#[global] Arguments borrow_structR {_ _ _ _} _ _ {_} : assert.

Section borrow_structR.
  Context `{Σ : cpp_logic} {σ : genv} (cls : globname).

  #[global] Instance BorrowStructR_proper : Proper ((⊣⊢) ==> iff) (BorrowStructR cls).
  Proof. intros R1 R2 HR. rewrite /BorrowStructR. by setoid_rewrite HR. Qed.

  #[global] Instance structR_borrow_structR q : BorrowStructR cls (structR cls q).
  Proof. red. iIntros "S". iExists q. iFrame "S". by iIntros "$". Qed.

  #[global] Instance sepR_borrow_structR_l R1 R2 :
    BorrowStructR cls R1 -> BorrowStructR cls (R1 ** R2).
  Proof.
    intros ?; red. iIntros "[A $]". iDestruct (borrow_structR cls R1 with "A") as (q) "[S W]".
    iExists q. iFrame "S". iExact "W".
  Qed.

  #[global] Instance sepR_borrow_structR_r R1 R2 :
    BorrowStructR cls R2 -> BorrowStructR cls (R1 ** R2).
  Proof.
    intros ?; red. iIntros "[$ A]". iDestruct (borrow_structR cls R2 with "A") as (q) "[S W]".
    iExists q. iFrame "S". iExact "W".
  Qed.

  #[global] Instance orR_borrow_structR R1 R2 :
    BorrowStructR cls R1 -> BorrowStructR cls R2 -> BorrowStructR cls (R1 \\// R2).
  Proof.
    intros ??; red. iIntros "[A|A]".
    - iDestruct (borrow_structR cls R1 with "A") as (q) "[S W]".
      iExists q. iFrame "S". iIntros "S". iLeft. by iApply "W".
    - iDestruct (borrow_structR cls R2 with "A") as (q) "[S W]".
      iExists q. iFrame "S". iIntros "S". iRight. by iApply "W".
  Qed.

  #[global] Instance existsR_borrow_structR {A} (R : A -> Rep) :
    (∀ x, BorrowStructR cls (R x)) -> BorrowStructR cls (Exists x, R x).
  Proof.
    intros ?; red. iIntros "[%x A]". iDestruct (borrow_structR cls (R x) with "A") as (q) "[S W]".
    iExists q. iFrame "S". iIntros "S". iExists x. by iApply "W".
  Qed.

  Lemma borrow_structR_live_rep R : BorrowStructR cls R -> LiveRep R.
  Proof.
    intros HB p. rewrite HB _at_exists. iIntros "[%q R]".
    rewrite _at_sep. iDestruct "R" as "[S _]". iApply (live_rep with "S").
  Qed.
End borrow_structR.
