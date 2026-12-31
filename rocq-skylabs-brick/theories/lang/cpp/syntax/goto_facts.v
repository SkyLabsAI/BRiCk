(*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)
Require Import skylabs.prelude.base.
Require Import skylabs.lang.cpp.syntax.core.
Require Import skylabs.lang.cpp.syntax.stmt.
Require Import skylabs.lang.cpp.syntax.goto.

(** * Facts about the targets and the exits of a <<goto>>

The model of [model/opsem] uses these facts to prove the rules of <<goto>>. *)

Implicit Types (l : ident) (ls : list ident) (s : Stmt) (ss : list Stmt).

(** ** Lists of labels *)

Lemma labels_app_nil_r ls : labels_app ls nil = ls.
Proof. by elim: ls => [|l ls /= ->]. Qed.

Lemma is_label_app l ls1 ls2 :
  is_label l (labels_app ls1 ls2) = is_label l ls1 || is_label l ls2.
Proof. exact: existsb_app. Qed.

Lemma is_label_cons l l' ls : is_label l (l' :: ls) = bool_decide (l = l') || is_label l ls.
Proof. done. Qed.

Lemma is_label_filter l (f : ident -> bool) ls :
  is_label l (List.filter f ls) = is_label l ls && f l.
Proof.
  elim: ls => [|l' ls IH] //=.
  destruct (f l') eqn:Hf; rewrite /= IH; case_bool_decide as Hl; subst; rewrite ?Hf //=.
  by rewrite andb_false_r.
Qed.

Lemma is_label_without l ls ls' :
  is_label l (labels_without ls ls') = is_label l ls && negb (is_label l ls').
Proof. apply is_label_filter. Qed.

(** Case analysis on all the memberships of a goal. *)
Ltac solve_labels :=
  rewrite ?is_label_app ?is_label_without ?is_label_cons;
  repeat match goal with
  | |- context [is_label ?l ?ls] => is_var ls; destruct (is_label l ls)
  | |- context [is_label ?l (?f ?x)] => destruct (is_label l (f x))
  | |- context [bool_decide ?P] => destruct (bool_decide P)
  end;
  done.

(** ** Targets *)

Lemma goto_targets_head l s :
  is_label l (goto_targets s) = is_label l (head_labels s) || is_label l (inner_goto_targets s).
Proof. induction s => //. cbn -[is_label]. by rewrite !is_label_cons IHs orb_assoc. Qed.

Lemma block_goto_targets_cons s ss :
  block_goto_targets (s :: ss) =
  labels_app (goto_targets s) (if goto_can_skip s then block_goto_targets ss else nil).
Proof. done. Qed.

(** A declaration has no nested labels. *)
Lemma decl_goto_targets s : is_decl s = true -> goto_targets s = head_labels s.
Proof.
  induction s => //= H; first by have {}H : is_decl s = true := H; rewrite H.
  by rewrite IHs.
Qed.

Lemma decl_inner_goto_targets s : is_decl s = true -> inner_goto_targets s = nil.
Proof.
  induction s => //= H. by have {}H : is_decl s = true := H; rewrite H.
Qed.

Lemma is_label_back_goto_targets l s ss :
  is_label l (back_goto_targets s ss) =
  is_label l (inner_goto_targets s) &&
  existsb (fun s => is_label l (goto_exits s)) (s :: ss).
Proof.
  rewrite /back_goto_targets. destruct (inner_goto_targets s) => //.
  by rewrite is_label_filter.
Qed.

Lemma is_label_case_goto_targets l b :
  is_label l (case_goto_targets b) =
  is_label l (block_goto_targets b) &&
  existsb (fun ss => is_label l (goto_exits (Sseq ss))) (switch_entries b).
Proof.
  rewrite /case_goto_targets /block_goto_targets.
  destruct (goto_targets (Sseq b)) => //. by rewrite is_label_filter.
Qed.

(** ** The exits of a block *)

Lemma block_goto_exits_cons before s ss :
  block_goto_exits before (s :: ss) =
  labels_app
    (labels_without (goto_exits s)
       (labels_app (labels_app (goto_targets s) before) (block_goto_targets ss)))
    (block_goto_exits (labels_app (goto_targets s) before) ss).
Proof. done. Qed.

Lemma block_goto_exits_before l ss : forall before,
  is_label l (block_goto_exits before ss) =
  is_label l (block_goto_exits nil ss) && negb (is_label l before).
Proof.
  induction ss as [|s ss IH] => before //. rewrite !block_goto_exits_cons.
  rewrite labels_app_nil_r !is_label_app.
  rewrite (IH (labels_app (goto_targets s) before)) (IH (goto_targets s)).
  rewrite !is_label_without !is_label_app.
  by destruct (is_label l (goto_exits s)), (is_label l (goto_targets s)),
    (is_label l before), (is_label l (block_goto_targets ss)), (is_label l (block_goto_exits nil ss)).
Qed.

Lemma goto_exits_block_cons l s ss :
  is_label l (goto_exits (Sseq (s :: ss))) =
  negb (is_label l (goto_targets s)) &&
  (is_label l (goto_exits s) && negb (is_label l (block_goto_targets ss)) ||
   is_label l (goto_exits (Sseq ss))).
Proof.
  rewrite !goto_exits_Sseq block_goto_exits_cons is_label_app block_goto_exits_before.
  rewrite labels_app_nil_r is_label_without is_label_app.
  by destruct (is_label l (goto_exits s)), (is_label l (goto_targets s)),
    (is_label l (block_goto_targets ss)), (is_label l (block_goto_exits nil ss)).
Qed.

(** The jump of a <<goto>> into the block after it does not leave that block. *)
Lemma goto_exits_goto l l' ss :
  is_label l (block_goto_targets ss) = true ->
  is_label l' (goto_exits (Sseq (Sgoto l :: ss))) = is_label l' (goto_exits (Sseq ss)).
Proof.
  move=> Hl. rewrite goto_exits_block_cons /= orb_false_r.
  case_bool_decide => //. subst l'. by rewrite Hl.
Qed.

Lemma goto_exits_decl_goto l l' ds ss :
  is_label l (block_goto_targets ss) = true ->
  is_label l' (goto_exits (Sseq (Sdecl ds :: Sgoto l :: ss))) = is_label l' (goto_exits (Sseq ss)).
Proof. move=> Hl. by rewrite goto_exits_block_cons /= goto_exits_goto. Qed.

(** An exit of a block is an exit of one of its statements. *)
Lemma goto_exits_block_elem l ss :
  is_label l (goto_exits (Sseq ss)) = true ->
  existsb (fun s => is_label l (goto_exits s)) ss = true.
Proof.
  induction ss as [|s ss IH] => //. rewrite goto_exits_block_cons /=.
  move=> /andb_prop [_ /orb_prop [/andb_prop [-> _] //|/IH ->]]. by rewrite orb_true_r.
Qed.

(** The exits of the statement after an init statement and a declaration
    without labels ([pre_stmt] in [logic/stmt.v]). *)
Lemma goto_exits_after_init l i s0 :
  is_label l (goto_exits (Sseq [i; s0])) = true ->
  is_label l (goto_exits i) = true \/
  is_label l (goto_exits s0) = true /\ is_label l (goto_targets s0) = false.
Proof.
  rewrite !goto_exits_block_cons !block_goto_targets_cons.
  have -> : is_label l (goto_exits (Sseq nil)) = false by [].
  have -> : block_goto_targets nil = nil by [].
  destruct (is_label l (goto_exits i)); first by left.
  destruct (is_label l (goto_exits s0)), (is_label l (goto_targets s0)),
    (is_label l (goto_targets i)) => //=; by right.
Qed.

Lemma goto_exits_after_decl l ds s0 :
  is_label l (goto_exits (Sseq [Sdecl ds; s0])) = true ->
  is_label l (goto_exits s0) = true /\ is_label l (goto_targets s0) = false.
Proof. by move=> /goto_exits_after_init [//|]. Qed.

Lemma goto_exits_after_init_decl l i ds s0 :
  is_label l (goto_exits (Sseq [i; Sdecl ds; s0])) = true ->
  is_label l (goto_exits i) = true \/
  is_label l (goto_exits s0) = true /\ is_label l (goto_targets s0) = false.
Proof.
  rewrite goto_exits_block_cons => /andb_prop [_ /orb_prop [/andb_prop [H _]|H]]; first by left.
  right. exact: goto_exits_after_decl H.
Qed.
