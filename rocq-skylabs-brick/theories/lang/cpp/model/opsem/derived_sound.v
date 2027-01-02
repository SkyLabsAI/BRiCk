(*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)

(** * The derived rules of [EXPR_RULES] and [STMT_RULES]

The module types [EXPR_RULES] ([logic/expr.v]) and [STMT_RULES]
([logic/stmt.v]) have axioms and also lemmas that are proved from the
axioms (derived rules). A module of these types must have the derived rules
too. The lemmas of this file are copies of these derived rules, with their
proofs, from [logic/expr.v] and [logic/stmt.v]. The only change is the name
of the module of the definitions of [Stmt]: [Env.S] in place of [D]. The
proofs use the soundness lemmas of [expr_sound.v] and [stmt_sound.v], which
have the names of the axioms.

If [logic/] splits these module types into the axioms and the derived
rules, an [Include] of the module type of the derived rules replaces this
file. *)

Require Import skylabs.iris.extra.proofmode.proofmode.

Require Import skylabs.lang.cpp.logic.
Require Import skylabs.lang.cpp.model.opsem.sound_base.
Require Import skylabs.lang.cpp.model.opsem.call_sound.
Require Import skylabs.lang.cpp.model.opsem.expr_sound.
Require Import skylabs.lang.cpp.model.opsem.stmt_sound.

Module Type derived_sound_F (Import Mem : OPSEM_MEM) (Import Env : OPSEM_ENV Mem)
    (Import expr_sound : expr_sound_F Mem Env)
    (Core : SOUND_CORE Mem Env)
    (Import stmt_sound : stmt_sound_F Mem Env Core).
Import Env.WPE Env.const Env.builtins Env.cptr Env.destroy Env.initializers Env.call Env.func Env.atomics Env.E Env.S Env.E__newdelete Env.E__bitfield.

(** The derived rules of [EXPR_RULES]. *)
Section with_resolve.
  Context `{Σ : cpp_logic} {resolve:genv}.
  Variables (tu : translation_unit) (ρ : region).

  #[local] Notation wp_glval := (wp_glval tu ρ).
  #[local] Notation wp_operand := (wp_operand tu ρ).

  Lemma wp_operand_cast_l2r_prim e Q :
      (
        letI* a, free := wp_glval e in
        Exists v,
        (Exists q, a |-> primR (erase_qualifiers $ type_of e) q v ** True) //\\
        load_result (erase_qualifiers $ type_of e) v (fun v' => Q v' free)
      ) |-- wp_operand (Ecast Cl2r e) Q.
  Proof.
    intros. rewrite -wp_operand_cast_l2r. iIntros "wp".
    iApply (wp_glval_wand with "wp"). iIntros (p f) "?".
    iStopProof. f_equiv; intro. f_equiv. f_equiv; intro.
    f_equiv. rewrite _at_primR _at_initializedR.
    iIntros "(_ & $ & $)".
  Qed.

  Lemma wp_operand_cast_l2r_raw : forall (e : Expr) Q,
      type_of e = Tuchar ->
      (letI* a, free := wp_glval e in
       Exists r,
       (Exists q, a |-> rawR q r ** True) //\\ Q (Vraw r) free)
    |-- wp_operand (Ecast Cl2r e) Q.
  Proof.
    intros. rewrite -wp_operand_cast_l2r /=. iIntros "wp".
    iApply (wp_glval_wand with "wp"). iIntros (p f) "(%r & H)".
    iExists (Vraw r). rewrite H load_result_not_float //.
    iStopProof. f_equiv. f_equiv; intro. f_equiv.
    iIntros "X".
    iDestruct (observe (has_type _ _) with "X" ) as "#?".
    rewrite rawR.unlock initializedR.unlock _at_sep _at_pureR /=.
    iFrame "∗#".
  Qed.
End with_resolve.

(** The derived rules of [STMT_RULES]. *)
Section with_resolver.
  Context `{Σ : cpp_logic} {σ : genv}.
  Variable (tu : translation_unit).

  #[local] Notation wp := (wp tu).
  #[local] Notation wp_block := (wp_block tu).
  #[local] Notation wp_block_head := (wp_block_head tu).
  #[local] Notation while_unroll := (while_unroll tu).
  #[local] Notation for_unroll := (for_unroll tu).
  #[local] Notation do_unroll := (do_unroll tu).
  #[local] Notation Kinner := (Kinner tu).

  Implicit Types Q : Kpred.

  Lemma wp_block_label_unroll ρ s ss Q :
    head_labels s <> nil ->
    wp_block_head ρ s ss
      (Kinner ρ s ss Q (Klabel (head_labels s) (wp_block ρ (s :: ss) Q) Q))
    |-- wp_block ρ (s :: ss) Q.
  Proof.
    intros Hls. rewrite [X in _ |-- X]wp_block_unfold /Kpast /Klabels.
    destruct (head_labels s) as [|l ls]; first done.
    rewrite Kagain_eq. iIntros "H". iApply (wp_block_head_frame with "[] H").
    iIntros (rt). iApply Kinner_frame. iSplit; first by iIntros (?) "$".
    iIntros (?). iApply Klabel_frame. iSplit; last by iIntros (?) "$".
    iApply wp_seq.
  Qed.

  Lemma wp_block_label_once ρ s ss Q :
    head_labels s <> nil ->
    wp_block_head ρ s ss (Kinner ρ s ss Q (Klabel (head_labels s) False Q))
    |-- wp_block ρ (s :: ss) Q.
  Proof.
    intros Hls. rewrite -wp_block_label_unroll //.
    iIntros "H". iApply (wp_block_head_frame with "[] H").
    iIntros (rt). iApply Kinner_frame. iSplit; first by iIntros (?) "$".
    iIntros (?). iApply Klabel_frame. iSplit; last by iIntros (?) "$".
    by iIntros "[]".
  Qed.

  Lemma wp_block_label_inv (P : mpred) ρ s ss Q :
    head_labels s <> nil ->
    P ** □ (P -* wp_block_head ρ s ss (Kinner ρ s ss Q (Klabel (head_labels s) P Q)))
    |-- wp_block ρ (s :: ss) Q.
  Proof.
    intros Hls. iIntros "[P #H]".
    iAssert (□ (P -* wp_block ρ (s :: ss) Q))%I with "[]" as "#PW"; last by iApply "PW".
    iLöb as "IH". iIntros "!> P". iApply wp_block_label_unroll; first done.
    iApply (wp_block_head_later_frame with "[] (H P)").
    iIntros "!>" (rt). iApply Kinner_frame. iSplit; first by iIntros (?) "$".
    iIntros (?). iApply Klabel_frame. iSplit; last by iIntros (?) "$".
    iApply "IH".
  Qed.

  Theorem wp_while_inv I : forall ρ decl test body Q,
      I |-- while_unroll ρ decl test body (Kloop (|> I) Q) ->
      I |-- wp ρ (Swhile decl test body) Q.
  Proof.
    intros.
    iLöb as "IH".
    iIntros "I".
    iApply wp_while_unroll.
    rewrite {2}H.
    iRevert "I"; iApply wp_frame; first reflexivity.
    iIntros (rt) "K"; destruct rt; simpl; eauto.
    - iApply "IH"; eauto.
    - iApply "IH"; eauto.
  Qed.

  Lemma wp_while_inv_nolater I : forall ρ decl test body Q,
      I |-- Unfold (@Env.S.while_unroll) (while_unroll ρ decl test body (Kloop I Q)) ->
      I |-- wp ρ (Swhile decl test body) Q.
  Proof.
    intros.
    iApply wp_while_inv.
    rewrite {1}H.
    iApply wp_frame; first reflexivity.
    iIntros (rt); destruct rt; simpl; eauto.
  Qed.

  Theorem wp_for_inv I : forall ρ decl test incr body Q,
      I |-- for_unroll ρ decl test incr body (Kloop (|> I) Q) ->
      I |-- wp ρ (Sfor None decl test incr body) Q.
  Proof.
    intros * H. iLöb as "IH". iIntros "I".
    iApply wp_for_unroll. rewrite {2}H.
    iRevert "I". iApply for_unroll_frame.
    iIntros (rt); destruct rt; simpl; eauto.
    all: iIntros "I !>"; iApply "IH"; eauto.
  Qed.

  Lemma wp_for_inv_nolater I : forall ρ decl test incr body Q,
      I |-- Unfold (@Env.S.for_unroll) (for_unroll ρ decl test incr body (Kloop (|> I) Q)) ->
      I |-- wp ρ (Sfor None decl test incr body) Q.
  Proof. intros * H. apply wp_for_inv. exact H. Qed.

  Theorem wp_do_inv I : forall ρ body test Q,
      I |-- do_unroll ρ body test (Kloop (|> I) Q) ->
      I |-- wp ρ (Sdo body test) Q.
  Proof.
    intros.
    iLöb as "IH".
    iIntros "I".
    iApply wp_do_unroll.
    rewrite {2}H /do_unroll.
    iRevert "I"; iApply wp_frame; first reflexivity.
    iIntros (rt) "K"; destruct rt; simpl; eauto.
    { iRevert "K"; iApply wp_test_frame; iIntros (??).
      iApply interp_frame; case_match; eauto.
      iIntros "? !>"; iApply "IH"; eauto. }
    { iRevert "K"; iApply wp_test_frame; iIntros (??).
      iApply interp_frame; case_match; eauto.
      iIntros "? !>"; iApply "IH"; eauto. }
  Qed.

  Lemma wp_do_inv_nolater I : forall ρ body test Q,
      I |-- Unfold (@Env.S.do_unroll) (do_unroll ρ body test (Kloop I Q)) ->
      I |-- wp ρ (Sdo body test) Q.
  Proof.
    intros.
    apply wp_do_inv.
    rewrite {1}H /do_unroll.
    iIntros "X"; iRevert "X".
    iApply wp_frame; first reflexivity.
    iIntros (rt); destruct rt; simpl; eauto.
    all: iApply wp_test_frame; iIntros (??).
    all: iApply interp_frame; case_match; eauto.
  Qed.
End with_resolver.

End derived_sound_F.
