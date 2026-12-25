(*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)

(** * The axioms of [logic/const.v] for the model of [wp_const]

Each lemma of this file is an axiom of the module type [CONST_SIG], with
[wp_const_m] in the place of [wp_const]. The module [ConstModel]
([wpe_model.v]) uses them. *)

Require Import skylabs.iris.extra.proofmode.proofmode.

Require Import skylabs.lang.cpp.logic.
Require Import skylabs.lang.cpp.model.opsem.machine.
Require Import skylabs.lang.cpp.model.opsem.state_interp.
Require Import skylabs.lang.cpp.model.opsem.wp_model.

#[local] Set Printing Coercions.

Section with_cpp.
  Context {thread_info : biIndex} {Σ : gFunctors} {CL : cpp_logic thread_info Σ}.
  Context {σ : genv} {MM : MachineMem} {SI : StateInterp σ}.

  Lemma wp_const_m_frame tu tu' f t a ty Q Q' :
    type_table_le tu.(types) tu'.(types) ->
    (Q -∗ Q') ⊢ wp_const_m tu f t a ty Q -∗ wp_const_m tu' f t a ty Q'.
  Proof.
    intros _. iIntros "HQ H" (K Φ) "HK".
    iApply "H". iIntros "Q". iApply "HK". by iApply "HQ".
  Qed.

  Lemma wp_const_m_shift tu f t a ty Q :
    (|={⊤}=> wp_const_m tu f t a ty (|={⊤}=> Q)) ⊢ wp_const_m tu f t a ty Q.
  Proof.
    iIntros "H" (K Φ) "HK". iMod "H".
    iApply "H". iIntros ">Q". by iApply "HK".
  Qed.

  (** [wp_const_body] is local to [logic/const.v]. Thus the full name. *)
  Lemma wp_const_m_intro tu f t a ty Q :
    Reduce (skylabs.lang.cpp.logic.const.wp_const_body ⊤ (wp_const_m tu) tu f t a ty Q)
    ⊢ wp_const_m tu f t a ty Q.
  Proof.
    iIntros "H" (K Φ) "HK".
    destruct (decompose_type ty) as [cv rty] eqn:Hd.
    destruct (q_const cv) eqn:Hc.
    { iMod "H". iApply mwp_tau; first by rewrite /= /plan_const Hd Hc.
      iIntros "!>". by iApply "HK". }
    destruct (const_scalar rty) as [ety|] eqn:Hs; last first.
    { iApply mwp_loop. rewrite /= /plan_const Hd Hc Hs. by case_bool_decide. }
    case: (decide (cQp.frac f = 1%Qp /\ cQp.frac t = 1%Qp)) => Hft; last first.
    { iApply mwp_loop. rewrite /= /plan_const Hd Hc Hs. by rewrite bool_decide_false. }
    destruct f as [cf qf], t as [ct qt]. simpl in Hft. destruct Hft as [-> ->].
    iMod "H".
    iAssert (∃ v, a |-> tptstoR ety (cQp.mk cf 1) v ∗
               (a |-> tptstoR ety (cQp.mk ct 1) v -∗ |={⊤}=> Q))%I with "[H]" as "(%v & Hp & H)".
    { destruct rty; simplify_eq/=; iExact "H". }
    iApply (mwp_retag with "Hp").
    { by rewrite /= /plan_const Hd Hc Hs bool_decide_true. }
    iIntros "!> Hp". iMod ("H" with "Hp") as "Q". by iApply "HK".
  Qed.

  (** [plan_const] takes one step for an already-const type or a
      supported scalar. For other types it loops. Only the scalar
      step exchanges resources with the memory interpretation. *)
  Definition const_inner (f t : cQp.t) (a : ptr) (ty : decltype) (Q : epred) : mpred :=
    (let '(cv, rty) := decompose_type ty in
    if q_const cv then |={∅}=> Q
    else
      match const_scalar rty with
      | Some ety =>
          |={∅}=> ∃ v, a |-> tptstoR ety f v ∗
                    (a |-> tptstoR ety t v -∗ |={∅}=> Q)
      | None => True
      end)%I.

  Lemma const_inner_intro (tu : translation_unit) :
    const_intro_at ∅ tu const_inner.
  Proof.
    intros f t a ty Q. rewrite /const_inner.
    destruct (decompose_type ty) as [cv rty]. destruct (q_const cv); first done.
    destruct rty; try done; by iIntros "_".
  Qed.

  Lemma wp_const_m_atomic_intro tu f t a ty Q (P : mpred) :
    (forall cast, const_intro_at ∅ tu cast ->
       P |-- |={⊤,∅}=> cast f t a ty (|={∅,⊤}=> Q)) ->
    P ⊢ wp_const_m tu f t a ty Q.
  Proof.
    intros H. rewrite (H _ (const_inner_intro tu)) /const_inner.
    iIntros "H" (K Φ) "HK".
    destruct (decompose_type ty) as [cv rty] eqn:Hd.
    destruct (q_const cv) eqn:Hc.
    { iApply mwp_fupd. iMod "H" as "H". iMod "H" as "H". iMod "H" as "Q".
      iModIntro. iApply mwp_tau; first by rewrite /= /plan_const Hd Hc.
      iIntros "!>". by iApply "HK". }
    destruct (const_scalar rty) as [ety|] eqn:Hs; last first.
    { iApply mwp_loop. rewrite /= /plan_const Hd Hc Hs. by case_bool_decide. }
    case: (decide (cQp.frac f = 1%Qp /\ cQp.frac t = 1%Qp)) => Hft; last first.
    { iApply mwp_loop. rewrite /= /plan_const Hd Hc Hs. by rewrite bool_decide_false. }
    destruct f as [cf qf], t as [ct qt]. simpl in Hft. destruct Hft as [-> ->].
    have Hp : plan σ (Fconst (cQp.mk cf 1) (cQp.mk ct 1) a ty, K) =
        Aretag ety cf ct a (Fret Rdone, K).
    { by rewrite /= /plan_const Hd Hc Hs bool_decide_true. }
    iApply mwp_lift; first by rewrite Hp.
    iIntros (m) "Hm". iMod "H" as "H". iMod "H" as "(%v & V & close)".
    iDestruct (mem_interp_retag _ _ cf ct with "Hm V") as "[%Hred Hretag]".
    iModIntro. iSplit.
    { iPureIntro. destruct Hred as [m' ?]. exists (Fret Rdone, K), m'.
      by rewrite /mstep Hp. }
    iIntros "!>" (c1 m'). rewrite /mstep Hp /=. iIntros ([Hs' ->]).
    iMod ("Hretag" $! m' with "[//]") as "[$ V]".
    iMod ("close" with "V") as "H". iMod "H" as "Q". by iApply "HK".
  Qed.
End with_cpp.
