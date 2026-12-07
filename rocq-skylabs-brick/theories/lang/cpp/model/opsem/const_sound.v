(*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)

(** * Soundness of the rules for [wp_const]

Each lemma of this file has the statement of an axiom of [logic/const.v].
The model [wp_const_m] gives [wp_const] an elimination: the machine changes
the constness of a scalar object in one step ([Fconst]). *)

Require Import skylabs.iris.extra.proofmode.proofmode.

Require Import skylabs.lang.cpp.logic.
Require Import skylabs.lang.cpp.model.opsem.sound_base.

#[local] Set Printing Coercions.

Section with_cpp.
  Context {thread_info : biIndex} {Σ : gFunctors} {CL : cpp_logic thread_info Σ}.
  Context {σ : genv} {MM : MachineMem} {SI : StateInterp σ}.
  Context {WM : WpModel}.

  #[local] Set Default Proof Using "WM".

  Lemma wp_const_unfold tu from to p ty Q :
    wp_const tu from to p ty Q = wp_const_m tu from to p ty Q.
  Proof. by rewrite -wp_const_unseal. Qed.

  Lemma wp_const_frame_sound tu tu' f t a ty Q Q' :
    type_table_le tu.(types) tu'.(types) ->
    (Q -∗ Q') ⊢ wp_const tu f t a ty Q -∗ wp_const tu' f t a ty Q'.
  Proof.
    intros _. rewrite !wp_const_unfold. iIntros "HQ H" (K Φ) "HK".
    iApply "H". iIntros "Q". iApply "HK". by iApply "HQ".
  Qed.

  Lemma wp_const_shift_sound tu f t a ty Q :
    (|={⊤}=> wp_const tu f t a ty (|={⊤}=> Q)) ⊢ wp_const tu f t a ty Q.
  Proof.
    rewrite !wp_const_unfold. iIntros "H" (K Φ) "HK". iMod "H".
    iApply "H". iIntros ">Q". by iApply "HK".
  Qed.
  Lemma wp_const_intro_sound :
    ltac:(let T := type of (@wp_const_intro thread_info Σ CL σ) in exact T).
  Proof.
    intros tu f t a ty Q. rewrite (wp_const_unfold tu f t a ty Q). iIntros "H" (K Φ) "HK".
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

  (** The statements agree with the axioms of [logic/const.v]. *)
  Goal ltac:(let T := type of (@wp_const_frame thread_info Σ CL σ) in exact T).
  Proof. exact: wp_const_frame_sound. Qed.
  Goal ltac:(let T := type of (@wp_const_shift thread_info Σ CL σ) in exact T).
  Proof. exact: wp_const_shift_sound. Qed.
End with_cpp.
