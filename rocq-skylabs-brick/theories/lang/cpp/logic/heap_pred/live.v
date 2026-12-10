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

[LiveRep R] states that ownership of [R] at [p] makes the allocation of [p]
live: [p |-> R ⊢ <absorb> live_ptr p].

- [live_ptr] is not persistent, so this cannot be an [Observe] instance.
- The conclusion is absorbing, because the primitive axioms
  ([_at_tptstoR_live], [struct_padding_live], [union_padding_live]) consume
  the points-to fact. A form that gives [R] back (such as
  [live_ptr p ** (live_ptr p -* p |-> R)]) does not follow from them.
- Rules that need liveness ask for [<absorb> live_ptr p ∧ Q]. The client
  proves the left conjunct from [R] with [LiveRep R], and keeps [R] for [Q].
  [ptr_comparable] uses the same pattern.

Liveness is per allocation (see [live_ptr]), so it moves along any offset
([live_ptr_offset]). Thus [LiveRep R] also gives liveness of [p] from
[p ,, o |-> R] ([live_rep_offset]).

Reps that own no memory have no instance: [pureR], [emp], [validR],
[type_ptrR], zero-sized [anyR] and [blockR], empty arrays.
*)
Class LiveRep `{Σ : cpp_logic} (R : Rep) : Prop :=
  live_rep : ∀ p, p |-> R ⊢ <absorb> live_ptr p.
#[global] Hint Mode LiveRep - - - ! : typeclass_instances.
#[global] Arguments live_rep {_ _ _} _ {_} _ : assert.

Section with_cpp.
  Context `{Σ : cpp_logic}.

  #[global] Instance LiveRep_flip_mono : Proper (flip (⊢) ==> impl) LiveRep.
  Proof. intros R1 R2 HR H1 p. by rewrite HR. Qed.
  #[global] Instance LiveRep_proper : Proper ((⊣⊢) ==> iff) LiveRep.
  Proof. intros R1 R2 HR. split; apply LiveRep_flip_mono; rewrite /flip HR //. Qed.

  (** Liveness is a property of the allocation, so it moves from [p ,, o] to [p]. *)
  Lemma live_ptr_offset p o : live_ptr (p ,, o) ⊢ live_ptr p.
  Proof.
    rewrite /live_ptr.
    destruct (ptr_alloc_id (p ,, o)) as [aid|] eqn:Hid; last by iIntros "[]".
    by rewrite -(ptr_alloc_id_offset (p := p) (o := o)) ?Hid.
  Qed.

  (** The converse needs an allocation ID at [p ,, o], which validity gives. *)
  Lemma live_ptr_offset_valid p o :
    (p ,, o) |-> validR ⊢ live_ptr p -∗ live_ptr (p ,, o).
  Proof.
    rewrite _at_validR_alloc_id. iIntros "%Hs L".
    by rewrite /live_ptr (ptr_alloc_id_offset Hs).
  Qed.

  Lemma live_rep_offset R `{!LiveRep R} p o :
    p ,, o |-> R ⊢ <absorb> live_ptr p.
  Proof. by rewrite live_rep live_ptr_offset. Qed.

  Lemma live_rep_at R `{!LiveRep R} p :
    p |-> R ⊢ live_ptr p ** True.
  Proof. by rewrite live_rep /bi_absorbingly comm. Qed.

  (** Helper to prove [LiveRep] of a Rep defined with [as_Rep]. *)
  Lemma as_Rep_live_rep (P : ptr -> mpred) :
    (∀ p, P p ⊢ live_ptr p ** True) -> LiveRep (as_Rep P).
  Proof. intros HP p. by rewrite _at_as_Rep HP /bi_absorbingly comm. Qed.

  (** ** Connectives *)

  #[global] Instance falseR_live_rep : LiveRep False.
  Proof. intros p. rewrite _at_pure. iIntros "[]". Qed.

  #[global] Instance offsetR_live_rep o R :
    LiveRep R -> LiveRep (_offsetR o R).
  Proof. intros ? p. rewrite _at_offsetR. apply live_rep_offset, _. Qed.

  #[global] Instance sepR_live_rep_l R1 R2 :
    LiveRep R1 -> LiveRep (R1 ** R2).
  Proof. intros ? p. rewrite _at_sep live_rep. iIntros "[$ _]". Qed.

  #[global] Instance sepR_live_rep_r R1 R2 :
    LiveRep R2 -> LiveRep (R1 ** R2).
  Proof. intros ? p. rewrite _at_sep (live_rep R2). iIntros "[_ $]". Qed.

  #[global] Instance andR_live_rep_l R1 R2 :
    LiveRep R1 -> LiveRep (R1 //\\ R2).
  Proof. intros ? p. rewrite _at_and live_rep. apply bi.and_elim_l. Qed.

  #[global] Instance andR_live_rep_r R1 R2 :
    LiveRep R2 -> LiveRep (R1 //\\ R2).
  Proof. intros ? p. rewrite _at_and (live_rep R2). apply bi.and_elim_r. Qed.

  #[global] Instance orR_live_rep R1 R2 :
    LiveRep R1 -> LiveRep R2 -> LiveRep (R1 \\// R2).
  Proof. intros ?? p. rewrite _at_or !live_rep. by iIntros "[$|$]". Qed.

  #[global] Instance existsR_live_rep {A} (R : A -> Rep) :
    (∀ x, LiveRep (R x)) -> LiveRep (Exists x, R x).
  Proof. intros ? p. rewrite _at_exists. iIntros "[%x R]". by iApply live_rep. Qed.
End with_cpp.
