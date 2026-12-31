(*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)
Require Import skylabs.prelude.base.
Require Import skylabs.prelude.bytestring.
Require Import skylabs.lang.cpp.syntax.core.
Require Import skylabs.lang.cpp.syntax.stmt.

(** * The targets of a <<goto>>

These functions decide which labels a <<goto>> can reach. The rules of
<<goto>> ([jump_to] in [logic/stmt.v]) and the support report use them. *)

Definition is_label (l : ident) (ls : list ident) : bool :=
  existsb (fun l' => bool_decide (l = l')) ls.

(** [labels_app ls ls'] is [ls ++ ls']. The rules do not need this copy of
    [app]. It is here only for the performance of the automation:

    - The automation computes [goto_targets] and [goto_exits] of a program with
      [cbn], as a part of [Kinner] and [Kcase] ([logic/stmt.v]).
    - A client file can have <<Arguments app : simpl never>>. In such a file,
      [cbn] does not compute a list that uses [app]. This includes the empty
      list of a statement without labels.
    - Then [Kinner] and [Kcase] stay in the goal with two copies of the
      continuation, at each statement. In one client file, the proofs took 1.9
      times the instructions.

    Thus, use [labels_app], not [app] or [flat_map], in the functions of this
    file that the automation computes. *)
Fixpoint labels_app (ls ls' : list ident) : list ident :=
  match ls with
  | nil => ls'
  | l :: ls => l :: labels_app ls ls'
  end.

(** [head_labels s]: the labels of the statement [s], outermost first. *)
Fixpoint head_labels (s : Stmt) : list ident :=
  match s with
  | Slabeled l s => l :: head_labels s
  | _ => nil
  end.

(** [vardecl_no_init d]: [d] declares a variable without an initializer. C++
    permits a jump past such a declaration ([stmt.dcl]/2): cpp2v prints an
    initializer if the initialization is not vacuous. *)
Definition vardecl_no_init (d : VarDecl) : bool :=
  if d is Dvar _ _ None then true else false.

(** [is_unsupported s]: the statement [s], possibly labeled or with
    attributes, is unsupported. *)
Fixpoint is_unsupported (s : Stmt) : bool :=
  match s with
  | Slabeled _ s | Sattr _ s => is_unsupported s
  | Sunsupported _ => true
  | _ => false
  end.

(** [goto_can_skip s]: a jump into a block can go past the statement [s] of
    that block. [Sunsupported] stops the jump, for soundness. cpp2v prints the
    declaration <<__label__ L;>> of a GNU local label as [Sunsupported] at the
    start of its block. Thus, no jump enters a block with local labels, and a
    label that a jump finds is a label of the function, whose name is unique
    ([stmt.label]/1). *)
Definition goto_can_skip (s : Stmt) : bool :=
  match stmt_decl s with
  | Some ds => forallb vardecl_no_init ds
  | None => negb (is_unsupported s)
  end.

(** [header_can_enter init decl]: a jump can go into an <<if>>, a <<switch>> or
    a <<for>> with the init statement [init] and the condition declaration
    [decl]: the header has no declaration. *)
Definition header_can_enter (init : option Stmt) (decl : option VarDecl) : bool :=
  match init , decl with
  | None , None => true
  | Some s , None => negb (is_decl s)
  | _ , Some _ => false
  end.

(** [goto_targets s]: the labels in [s], at any depth, that a <<goto>> outside
    [s] can jump to.

    A jump does not go into a statement with a declaration in its header:
    [stmt.dcl]/2 forbids it, unless the declaration has no initializer. It
    does not go into <<if consteval>>, into a try-block or a handler
    ([except.pre]/2), or into an expression. *)
Fixpoint goto_targets (s : Stmt) : list ident :=
  match s with
  | Slabeled l s => l :: goto_targets s
  | Sattr _ s => if is_decl s then nil else goto_targets s
  | Swhile None _ s | Sdo s _ => goto_targets s
  | Sfor init decl _ _ s | Sswitch init decl _ s =>
      if header_can_enter init decl then goto_targets s else nil
  | Sif init decl _ thn els =>
      if header_can_enter init decl then labels_app (goto_targets thn) (goto_targets els) else nil
  | Sseq ss => foldr (fun s ls => labels_app (goto_targets s) (if goto_can_skip s then ls else nil)) nil ss
  | _ => nil
  end.

(** [block_goto_targets ss]: the labels that a <<goto>> before the statements
    [ss] of a block can jump to. *)
Definition block_goto_targets (ss : list Stmt) : list ident := goto_targets (Sseq ss).

(** [inner_goto_targets s]: the [goto_targets] of [s] without the labels of [s]
    itself. *)
Fixpoint inner_goto_targets (s : Stmt) : list ident :=
  match s with
  | Slabeled _ s => inner_goto_targets s
  | _ => goto_targets s
  end.

Lemma goto_targets_nil s :
  goto_targets s = nil -> head_labels s = nil /\ inner_goto_targets s = nil.
Proof. by destruct s. Qed.

(** [labels_without ls ls']: the labels of [ls] that are not in [ls']. *)
Definition labels_without (ls ls' : list ident) : list ident :=
  List.filter (fun l => negb (is_label l ls')) ls.

(** [goto_exits s]: the labels of the <<goto>> statements that can leave [s].
    A <<goto>> stays in a block if the block goes past its label before the
    <<goto>>, or finds it after the <<goto>>. A statement with a declaration in
    its header is a block of this declaration and the statement without it.

    The model of [model/opsem] proves that a run of [s] ends with no other
    <<goto>> ([may_exit]). *)
Fixpoint goto_exits (s : Stmt) : list ident :=
  match s with
  | Sgoto l => [l]
  | Slabeled _ s | Sattr _ s | Sdo s _ | Swhile None _ s => goto_exits s
  | Swhile (Some _) _ s => labels_without (goto_exits s) (goto_targets s)
  | Sfor init decl _ _ s =>
      labels_app (if init is Some i then goto_exits i else nil)
        (if decl is None then
           if header_can_enter init None then goto_exits s
           else labels_without (goto_exits s) (goto_targets s)
         else goto_exits s)
  | Sswitch init decl _ s =>
      labels_app (if init is Some i then goto_exits i else nil)
        (if header_can_enter init decl then goto_exits s
         else labels_without (goto_exits s) (goto_targets s))
  | Sif init decl _ thn els =>
      labels_app (if init is Some i then goto_exits i else nil)
        (if header_can_enter init decl then labels_app (goto_exits thn) (goto_exits els)
         else labels_without (labels_app (goto_exits thn) (goto_exits els))
                (labels_app (goto_targets thn) (goto_targets els)))
  | Sif_consteval thn els => labels_app (goto_exits thn) (goto_exits els)
  | Stry _ s hs =>
      labels_app (goto_exits s)
        (foldr (fun h ls => labels_app (goto_exits (Handler.body h)) ls) nil hs)
  | Sseq ss =>
      (fix go (before : list ident) (ss : list Stmt) : list ident :=
         match ss with
         | nil => nil
         | s :: ss =>
             let before := labels_app (goto_targets s) before in
             labels_app (labels_without (goto_exits s) (labels_app before (block_goto_targets ss)))
               (go before ss)
         end) nil ss
  | _ => nil
  end.

(** [block_goto_exits before ss]: the [goto_exits] of the statements [ss] of a
    block that went past the labels [before]. *)
Definition block_goto_exits : list ident -> list Stmt -> list ident :=
  fix go (before : list ident) (ss : list Stmt) : list ident :=
    match ss with
    | nil => nil
    | s :: ss =>
        let before := labels_app (goto_targets s) before in
        labels_app (labels_without (goto_exits s) (labels_app before (block_goto_targets ss)))
          (go before ss)
    end.

Lemma goto_exits_Sseq ss : goto_exits (Sseq ss) = block_goto_exits nil ss.
Proof. done. Qed.

(** [back_goto_targets s ss]: the [inner_goto_targets] of [s] that a <<goto>>
    in [s] or in the statements [ss] after it jumps back to. *)
Definition back_goto_targets (s : Stmt) (ss : list Stmt) : list ident :=
  match inner_goto_targets s with
  | nil => nil
  | ls => List.filter (fun l => existsb (fun s => is_label l (goto_exits s)) (s :: ss)) ls
  end.

(** [switch_entries b]: for each [case] and [default] of the body [b] of a
    <<switch>>, the statements after it. *)
Fixpoint switch_entries (b : list Stmt) : list (list Stmt) :=
  match b with
  | nil => nil
  | (Scase _ | Sdefault) :: ss => ss :: switch_entries ss
  | _ :: ss => switch_entries ss
  end.

(** [case_goto_targets b]: the labels in the body [b] of a <<switch>> that a
    <<goto>> jumps back to from after a [case] or [default] that the label
    comes before. *)
Definition case_goto_targets (b : list Stmt) : list ident :=
  match goto_targets (Sseq b) with
  | nil => nil
  | ls => List.filter (fun l => existsb (fun ss => is_label l (goto_exits (Sseq ss))) (switch_entries b)) ls
  end.
