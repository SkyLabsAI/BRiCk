(*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)
Require Import skylabs.iris.extra.proofmode.proofmode.
Require Import skylabs.lang.cpp.logic.entailsN.
Require Import skylabs.lang.cpp.specs.classy.
Require Import skylabs.lang.cpp.specs.wp_spec_compat.

Section map.
  Context {PROP : bi}.
  #[local] Notation callback := (WpSpec PROP nat nat).

  (** Model a function pointer by an abstract code predicate and pass
      the input list as the remaining arguments. Each call selects its
      postcondition before any of the result witnesses are available. *)
  Variable code : nat -> callback -> PROP.

  Definition prepare (s : callback) (x : nat) (Q : nat -> PROP) : PROP :=
    wp_spec_post s [x] (fun post => ([| forall y, post y ⊣⊢ Q y |] ∗ emp)%I).

  Lemma prepare_call s x Q : prepare s x Q ⊢ s [x] Q.
  Proof.
    rewrite -wp_spec_post_agree. iIntros "H".
    iApply (wp_spec_post_frame with "[] H"). iIntros (post) "[%Heq _]". iIntros (y).
    rewrite Heq. iIntros "$".
  Qed.

  Definition map_spec : WpSpec PROP nat (list nat) :=
    \with (s : callback) (xs : list nat) (Q : nat -> nat -> nat -> PROP)
    \arg{f} "callback" f
    \args xs
    \pre □ code f s
    \pre ([∗ list] i ↦ x ∈ xs, prepare s x (Q i x))
    \post{ys}[ys] ([∗ list] i ↦ x;y ∈ xs;ys, Q i x y).

  Context (P : nat -> PROP) (R : nat -> nat -> PROP).

  Definition step : callback :=
    \arg{x} "x" x
    \pre P x
    \post{y}[y] R x y.

  (** Ordinary calls still reduce to a wand at the specified result.
      Observers receive the whole predicate, including the return witness. *)
  Example step_call (args : list nat) (K : nat -> PROP) :
    step args K = (∃ x, [| args = [x] |] ∗ P x ∗ (∀ y, R x y -∗ K y))%I.
  Proof. reflexivity. Qed.

  Example step_observe (args : list nat) (F : (nat -> PROP) -> PROP) :
    wp_spec_post step args F =
      (∃ x, [| args = [x] |] ∗ P x ∗ F (fun v => ∃ y, [| v = y |] ∗ R x y))%I.
  Proof. reflexivity. Qed.

  Lemma prepare_step x : P x ⊢ prepare step x (R x).
  Proof.
    iIntros "P". iExists x. iSplitR; first done. iFrame.
    iSplit; last done. iPureIntro. intro y. apply ex_eq.
  Qed.

  Example map_step f xs :
    □ code f step ∗ ([∗ list] x ∈ xs, P x)
    ⊢ map_spec (f :: xs) (fun ys => ([∗ list] x;y ∈ xs;ys, R x y)%I).
  Proof.
    iIntros "[#H P]". iExists step, xs, (fun _ => R), f.
    iSplitR.
    - iPureIntro. change (f :: xs = List.rev_append (List.rev_append xs [f]) []).
      by rewrite !rev_append_rev rev_app_distr rev_involutive /= app_nil_r.
    - iSplitR; first done. iSplitL "P".
      + iApply (big_sepL_mono with "P"). intros. apply prepare_step.
      + iIntros (ys) "$".
  Qed.
End map.
