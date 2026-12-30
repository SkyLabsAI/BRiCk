(*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)
Require Import skylabs.prelude.base.
Require Import skylabs.lang.cpp.logic.
Require Import skylabs.lang.cpp.syntax.
Require Import skylabs.lang.cpp.syntax.supported.
Require Import skylabs.lang.cpp.parser.plugin.cpp2v.

(** * [case] and [default] after other labels and attributes

cpp2v prints the [case] and [default] labels of a statement as items of the body
of the <<switch>>, before the other labels and the attributes. Before, it printed
a block around <<case 0: int x;>> in <<L: case 0: int x;>>. That block is not in
the program, and it ends the scope of [x]. The rule [wp_switch] refused such a
body. *)

cpp.prog source flags "-std=c++20 --target=x86_64-linux-gnu" prog cpp:{{
// The assignments are to the inner [x]. The result is 1.
int labeled(int e) { int x = 1; switch (e) { L: case 0: int x; x = 2; } return x; }
int labeled_default(int e) { int x = 1; switch (e) { L: default: int x; x = 2; } return x; }
int attributed(int e) { int x = 1; switch (e) { [[likely]] case 0: int x; x = 2; } return x; }

// The result is 1 also here, where a jump goes past the declaration.
int jump_past() {
  int x = 1;
  goto M;
  switch (0) { L: case 0: int x; M: x = 2; }
  return x;
}

// Chains of labels. The result is 13 for 0, 12 for 1 to 3, 10 for 4 and 5, and 7
// for another [e].
int chain(int e) {
  int r = 0;
  switch (e) {
  L: M: case 0: r += 1;
  case 1: N: case 2 ... 3: r += 2;
  [[likely]] case 4: O: [[clang::suppress]] case 5: r += 10; break;
  P: default: r = 7;
  }
  return r;
}

// A jump back to a label before [case]. The result is 3.
int jump_back() {
  int n = 0;
  switch (0) { L: case 0: ++n; if (n < 3) goto L; }
  return n;
}

// A body that is not a compound statement.
int no_block(int e) { switch (e) L: case 0: return 1; return 0; }

// The block in the [switch] body is in the program: the [case] label is not an
// item of the body, and [wp_switch] refuses the body.
int in_block(int e) { switch (e) { L: { case 0: return 1; } } return 0; }
int in_if(int e) { switch (e) { case 0: if (e) L: case 1: return 1; } return 0; }
}}.

(** The body of the first <<switch>> of the function [n]. *)
Definition switch_body (n : name) : option (list Stmt) :=
  match source.(symbols) !! n with
  | Some (Ofunction f) =>
      if f.(f_body) is Some (Impl (Sseq ss)) then
        head (omap (fun s => if s is Sswitch _ _ _ (Sseq b) then Some b else None) ss)
      else None
  | _ => None
  end.

(** What [wp_switch] runs from each [case] and [default], if it accepts the
    body. The last entry of a body without [default] is the empty block. *)
Definition entries (n : name) : option (list (list Stmt)) :=
  switch_body n ≫= fun b =>
  List.map snd <$> wp_switch_block (Some (default_from_cases (get_cases b))) b.

Eval vm_compute in switch_body "labeled(int)".
Eval vm_compute in switch_body "labeled_default(int)".
Eval vm_compute in switch_body "attributed(int)".
Eval vm_compute in switch_body "jump_past()".
Eval vm_compute in switch_body "chain(int)".
Eval vm_compute in switch_body "jump_back()".
Eval vm_compute in switch_body "no_block(int)".
Eval vm_compute in switch_body "in_block(int)".
Eval vm_compute in switch_body "in_if(int)".

Eval vm_compute in entries "labeled(int)".
Eval vm_compute in entries "attributed(int)".
Eval vm_compute in entries "in_block(int)".
Eval vm_compute in entries "in_if(int)".

Eval vm_compute in
  List.map (fun e => (supported.report.resolved e, supported.report.status e))
    (supported.report.all source).
