(*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)
Require Import skylabs.prelude.base.
Require Import skylabs.lang.cpp.syntax.
Require Import skylabs.lang.cpp.semantics.
Require Import skylabs.lang.cpp.logic.

(** * The targets of a <<goto>>

Claude wrote this file.

[goto_targets] ([syntax/goto.v]) decides which nested labels a jump can reach.
The rules of <<goto>> and the machine of [model/opsem] use it. The proofs of
[model/opsem] show that the rules agree with the machine. This test shows that
[goto_targets] gives the right labels for two programs where the name of a
label or the printed scope is not enough. *)

(** ** GNU local labels

In an instance of a template, cpp2v prints a local label as an ordinary label
([Slabeled]), so two labels of a function can have the same name. It prints
the declaration <<__label__ L;>> as [Sunsupported], at the start of the block
([goto_can_skip]). Then the local labels of the block are not [goto_targets]. *)
Require Import skylabs.lang.cpp.parser.plugin.cpp2v.

cpp.prog source flags "-std=c++20" prog cpp:{{
template<int N> int sibling(int r) {
  { if (r == 0) goto L;
    { __label__ L; L: r = 1; } }
  L: return r + 2;
}
int call_sibling() { return sibling<0>(0); }

// The result is 1: [x = 2] assigns the inner [x].
int labeled_case() {
  int x = 1;
  goto M;
  switch (0) { L: case 0: int x; M: x = 2; }
  return x;
}
}}.

Definition body_of (tu : translation_unit) (n : name) : option Stmt :=
  match tu.(symbols) !! n with
  | Some (Ofunction f) => if f.(f_body) is Some (Impl s) then Some s else None
  | _ => None
  end.

(** The targets: only the label of the function. *)
Eval vm_compute in goto_targets <$> body_of source "template <int> sibling<0>(int) -> int".
(** No jump leaves the function. *)
Eval vm_compute in goto_exits <$> body_of source "template <int> sibling<0>(int) -> int".

(** ** A labeled <<case>>

The label [M] is a target, and the assignment is in the scope of the inner [x]. *)
Eval vm_compute in body_of source "labeled_case()".
Eval vm_compute in goto_targets <$> body_of source "labeled_case()".
Eval vm_compute in goto_exits <$> body_of source "labeled_case()".
Eval vm_compute in supported.report.status <$> supported.report.all source.

(** ** A file that stops [cbn] at [app]

[Kinner] and [Kcase] keep two copies of the continuation until their labels
compute, and the automation computes the labels with [cbn]. Thus, the labels
must also compute in a file with <<Arguments app : simpl never>>. *)
Section app_simpl_never.
  #[local] Arguments Datatypes.app : simpl never.

  Goal forall e : Expr,
    back_goto_targets
      (Sif None None e
         (Sseq [Sfor None None None None Sbreak;
                Sswitch None None e (Sseq [Sdefault; Sbreak])])
         (Sseq [Slabeled "L" Sskip; Stry false Sskip [Hcatch_all Sskip]]))
      [Sif_consteval Sskip Sskip; Sreturn (Some e)] = [].
  Proof. intros e. cbn. lazymatch goal with |- [] = [] => reflexivity end. Qed.

  Goal forall e : Expr,
    case_goto_targets [Scase (Exact 0); Slabeled "L" (Sexpr e); Sbreak; Sdefault; Sbreak] = [].
  Proof. intros e. cbn. lazymatch goal with |- [] = [] => reflexivity end. Qed.
End app_simpl_never.
