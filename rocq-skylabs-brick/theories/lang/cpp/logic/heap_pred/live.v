(*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)
Require Import skylabs.lang.cpp.logic.heap_pred.prelude.
Require Import skylabs.lang.cpp.logic.heap_pred.valid.

#[local] Set Printing Coercions.
Implicit Types (σ : genv) (p : ptr) (o : offset).

(** * Liveness from ownership

[LiveRep R] states that ownership of [R] makes the allocation of the
pointer live: [R ⊢ <absorb> liveR]. At a pointer, this reads
[p |-> R ⊢ <absorb> (p |-> liveR)] ([live_rep_at]).

- [liveR] is not persistent, so this cannot be an [Observe] instance.
- The conclusion is absorbing, because the primitive axioms
  ([tptstoR_live], [structR_live], [unionR_live]) consume the points-to
  fact. A form that gives [R] back (such as
  [liveR ** (liveR -* R)]) does not follow from them.
- Rules that need liveness ask for [<absorb> (p |-> liveR) ∧ Q]. The client
  proves the left conjunct from [p |-> R] with [LiveRep R], and keeps
  [p |-> R] for [Q]. [ptr_comparable] uses the same pattern.

Liveness is per allocation (see [liveR]), so it moves along any offset
([_at_liveR_offset]). Thus [LiveRep R] also gives liveness of [p] from
[p ,, o |-> R] ([live_rep_offset]).

Reps that own no memory have no instance: [pureR], [emp], [validR],
[type_ptrR], zero-sized [anyR] and [blockR], empty arrays.
*)
Class LiveRep `{Σ : cpp_logic} (R : Rep) : Prop :=
  live_rep : R ⊢ <absorb> liveR.
#[global] Hint Mode LiveRep - - - ! : typeclass_instances.
#[global] Arguments live_rep {_ _ _} _ {_} : assert.

Section with_cpp.
  Context `{Σ : cpp_logic}.

  #[global] Instance LiveRep_flip_mono : Proper (flip (⊢) ==> impl) LiveRep.
  Proof. intros R1 R2 HR H1. red. by etrans; [exact HR|exact H1]. Qed.
  #[global] Instance LiveRep_proper : Proper ((⊣⊢) ==> iff) LiveRep.
  Proof. intros R1 R2 HR. split; apply LiveRep_flip_mono; rewrite /flip HR //. Qed.

  (** Unfolding of [liveR]. *)
  Lemma _at_liveR p :
    p |-> liveR ⊣⊢ default False%I (live_alloc_id <$> ptr_alloc_id p).
  Proof. by rewrite /liveR _at_as_Rep. Qed.

  (** Liveness is a property of the allocation, so it moves from [p ,, o] to [p]. *)
  Lemma _at_liveR_offset p o : (p ,, o) |-> liveR ⊢ p |-> liveR.
  Proof.
    rewrite !_at_liveR.
    destruct (ptr_alloc_id (p ,, o)) as [aid|] eqn:Hid; last by iIntros "[]".
    by rewrite -(ptr_alloc_id_offset (p := p) (o := o)) ?Hid.
  Qed.

  (** The converse needs an allocation ID at [p ,, o], which validity gives. *)
  Lemma _at_liveR_offset_valid p o :
    valid_ptr (p ,, o) ⊢ p |-> liveR -∗ (p ,, o) |-> liveR.
  Proof.
    rewrite valid_ptr_alloc_id. iIntros "%Hs L".
    by rewrite !_at_liveR (ptr_alloc_id_offset Hs).
  Qed.

  Lemma live_rep_offset R `{!LiveRep R} p o :
    p ,, o |-> R ⊢ <absorb> (p |-> liveR).
  Proof.
    by rewrite (live_rep R) _at_absorbingly _at_liveR_offset.
  Qed.

  Lemma live_rep_at R `{!LiveRep R} p :
    p |-> R ⊢ p |-> liveR ** True.
  Proof. by rewrite (live_rep R) _at_absorbingly /bi_absorbingly comm. Qed.

  (** Helper to prove [LiveRep] of a Rep defined with [as_Rep]. *)
  Lemma as_Rep_live_rep (P : ptr -> mpred) :
    (∀ p, P p ⊢ p |-> liveR ** True) -> LiveRep (as_Rep P).
  Proof.
    intros HP. rewrite /LiveRep. apply Rep_entails_at => p.
    rewrite _at_as_Rep HP _at_absorbingly /bi_absorbingly comm. done.
  Qed.

  (** ** Connectives *)

  #[global] Instance falseR_live_rep : LiveRep False.
  Proof. rewrite /LiveRep. apply Rep_entails_at => p. rewrite _at_pure. iIntros "[]". Qed.

  #[global] Instance offsetR_live_rep o R :
    LiveRep R -> LiveRep (_offsetR o R).
  Proof.
    intros ?. rewrite /LiveRep. apply Rep_entails_at => p.
    rewrite _at_offsetR _at_absorbingly. apply live_rep_offset, _.
  Qed.

  #[global] Instance sepR_live_rep_l R1 R2 :
    LiveRep R1 -> LiveRep (R1 ** R2).
  Proof. intros ?. rewrite /LiveRep (live_rep R1). iIntros "[$ _]". Qed.

  #[global] Instance sepR_live_rep_r R1 R2 :
    LiveRep R2 -> LiveRep (R1 ** R2).
  Proof. intros ?. rewrite /LiveRep (live_rep R2). iIntros "[_ $]". Qed.

  #[global] Instance andR_live_rep_l R1 R2 :
    LiveRep R1 -> LiveRep (R1 //\\ R2).
  Proof. intros ?. rewrite /LiveRep (live_rep R1). apply bi.and_elim_l. Qed.

  #[global] Instance andR_live_rep_r R1 R2 :
    LiveRep R2 -> LiveRep (R1 //\\ R2).
  Proof. intros ?. rewrite /LiveRep (live_rep R2). apply bi.and_elim_r. Qed.

  #[global] Instance orR_live_rep R1 R2 :
    LiveRep R1 -> LiveRep R2 -> LiveRep (R1 \\// R2).
  Proof. intros ??. rewrite /LiveRep (live_rep R1) (live_rep R2). by iIntros "[$|$]". Qed.

  #[global] Instance existsR_live_rep {A} (R : A -> Rep) :
    (∀ x, LiveRep (R x)) -> LiveRep (Exists x, R x).
  Proof.
    intros ?. rewrite /LiveRep. iIntros "[%x R]". by iApply (live_rep (R x)).
  Qed.
End with_cpp.
