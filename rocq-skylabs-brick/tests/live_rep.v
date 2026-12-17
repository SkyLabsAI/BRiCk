(*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)
Require Import skylabs.lang.cpp.logic.
Require Import skylabs.lang.cpp.logic.raw.
Require Import skylabs.iris.extra.proofmode.proofmode.

(** [LiveRep] instances are found by typeclass search. *)
Section live_rep.
  Context `{Σ : cpp_logic} {σ : genv}.

  Goal ∀ ty q v, LiveRep (primR ty q v). Proof. apply _. Qed.
  Goal ∀ ty q, LiveRep (uninitR ty q). Proof. apply _. Qed.
  Goal ∀ q r, LiveRep (rawR q r). Proof. apply _. Qed.
  Goal ∀ cls q, LiveRep (structR cls q). Proof. apply _. Qed.
  Goal ∀ cls q i, LiveRep (unionR cls q i). Proof. apply _. Qed.

  Goal ∀ q, LiveRep (anyR Tint q). Proof. apply _. Qed.
  Goal ∀ q, LiveRep (anyR (Tarray Tint 2) q). Proof. apply _. Qed.
  Goal ∀ q, LiveRep (anyR (Tarray (Tarray Tint 2) 3) q). Proof. apply _. Qed.
  Goal ∀ cls q, LiveRep (anyR (Tnamed cls) q). Proof. apply _. Qed.
  (* A zero-sized array owns no memory. *)
  Goal ∀ q, LiveRep (anyR (Tarray Tint 0) q). Proof. intros. Fail apply _. Abort.
  Goal ∀ q, LiveRep (anyR (Tarray (Tarray Tint 0) 2) q). Proof. intros. Fail apply _. Abort.

  Goal ∀ q, LiveRep (blockR 4 q). Proof. apply _. Qed.
  Goal ∀ q, LiveRep (blockR 0 q). Proof. intros. Fail apply _. Abort.
  Goal ∀ q, LiveRep (tblockR Tint q). Proof. apply _. Qed.
  Goal ∀ q, LiveRep (tblockR (Tarray Tint 3) q). Proof. apply _. Qed.
  (* Class storage can be empty: no instance. *)
  Goal ∀ cls q, LiveRep (tblockR (Tnamed cls) q). Proof. intros. Fail apply _. Abort.

  (* Offsets, separating conjunction, disjunction, existentials. *)
  Goal ∀ f q v, LiveRep (_field f |-> primR Tint q v). Proof. apply _. Qed.
  Goal ∀ q v, LiveRep (.[ Tint ! 3 ] |-> primR Tint q v). Proof. apply _. Qed.
  Goal ∀ cls b q, LiveRep (_base cls b |-> structR b q). Proof. apply _. Qed.
  Goal ∀ (P : Prop) q v, LiveRep ([| P |] ** primR Tint q v). Proof. apply _. Qed.
  Goal ∀ q v, LiveRep (primR Tint q v \\// uninitR Tint q). Proof. apply _. Qed.
  Goal ∀ q, LiveRep (Exists v, primR Tint q v). Proof. apply _. Qed.
  Goal ∀ P : mpred, LiveRep (pureR P). Proof. intros. Fail apply _. Abort.
  Goal LiveRep validR. Proof. Fail apply _. Abort.

  (* Arrays need evidence that the list is non-empty. *)
  Goal ∀ q x xs, LiveRep (arrayR Tint (primR Tint q) (x :: xs)). Proof. apply _. Qed.
  Goal ∀ q x xs, LiveRep (arrayR Tint (primR Tint q) (xs ++ [x])). Proof. apply _. Qed.
  Goal ∀ q xs, LiveRep (arrayR Tint (primR Tint q) xs). Proof. intros. Fail apply _. Abort.
  Goal ∀ q xs, ListNonEmpty xs -> LiveRep (arrayR Tint (primR Tint q) xs). Proof. apply _. Qed.

  (* Use: liveness of [p] from a field of [p], keeping the field. *)
  Goal ∀ (p : ptr) f q v (Q : mpred),
    (p ,, _field f |-> primR Tint q v -∗ Q) ⊢
    p ,, _field f |-> primR Tint q v -∗ <absorb> (p |-> liveR) ∧ Q.
  Proof.
    iIntros (p f q v Q) "HQ R". iSplit.
    - iApply (live_rep_offset with "R").
    - by iApply "HQ".
  Qed.

  (** [BorrowStructR]: the padding at the object itself. *)
  Goal ∀ cls q, BorrowStructR cls (structR cls q). Proof. apply _. Qed.
  Goal ∀ cls f q v, BorrowStructR cls (_field f |-> primR Tint q v ** structR cls q).
  Proof. apply _. Qed.
  Goal ∀ cls q, BorrowStructR cls (Exists v, primR Tint q v ** structR cls 1$m).
  Proof. apply _. Qed.
  (* Not from a subobject, and not from another class. *)
  Goal ∀ cls b q, BorrowStructR cls (_base cls b |-> structR b q).
  Proof. intros. Fail apply _. Abort.
  Goal ∀ q, BorrowStructR "C" (structR "D" q).
  Proof. intros. Fail apply _. Abort.
  Goal ∀ cls q v, LiveRep (primR Tint q v ** structR cls q).
  Proof. intros. apply (borrow_structR_live_rep cls), _. Qed.
End live_rep.
