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
    Reduce (skylabs.lang.cpp.logic.const.wp_const_body (wp_const_m tu) tu f t a ty Q)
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
    rewrite !_at_tptstoR.
    iApply (mwp_retag with "Hp").
    { by rewrite /= /plan_const Hd Hc Hs bool_decide_true. }
    iIntros "!> Hp". iMod ("H" with "Hp") as "Q". by iApply "HK".
  Qed.
End with_cpp.
