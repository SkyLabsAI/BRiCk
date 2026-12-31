(*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)

(** The AST of the GNU operator <<common ?: el>> ([Eif2]). Each [Eopaque_ref n]
    must refer to the [Eif2 n] around it. *)
Require Import skylabs.lang.cpp.cpp.
Require Import skylabs.lang.cpp.parser.plugin.cpp2v.

#[duplicates(error)]
cpp.prog source flags "-std=c++23 --target=x86_64-linux-gnu" prog cpp:{{
int f();
int g(int a = f() ?: 3);
struct S { int a = f() ?: 4; };

// The common operand is an lvalue.
int &lvalue(int &a, int &b) { return a ?: b; }

// The common operand is the value of [a].
int prvalue(int a) { return a ?: 3; }

// Two nested conditionals have different numbers.
int nested(int &a, int &b, int &c) { return (a ?: b) ?: c; }

// Clang shares the default argument between the two calls. The two copies
// that cpp2v prints have different numbers.
int shared_default_argument() { return g() + g(); }

// The operands of a comma, <<&&>> and <<||>> have numbers that are different
// from the numbers of the enclosing conditional.
int in_comma(int a) { return a ?: (g(), g() + g()); }
int in_logical(int a) { return a ?: (g() && g()) || g(); }

// The same for a default member initializer.
void shared_default_member_init() { S s[2] = {{}, {}}; }

// The last operand is a <<throw;>>.
int rethrow() { try { return f(); } catch (int) { return f() ?: throw; } }
}}.

Definition body (n : name) : option Stmt :=
  match source.(symbols) !! n with
  | Some (Ofunction f) => match f.(f_body) with Some (Impl s) => Some s | _ => None end
  | _ => None
  end.

Eval vm_compute in body "lvalue(int&, int&)".
Eval vm_compute in body "prvalue(int)".
Eval vm_compute in body "nested(int&, int&, int&)".
Eval vm_compute in body "shared_default_argument()".
Eval vm_compute in body "in_comma(int)".
Eval vm_compute in body "in_logical(int)".
Eval vm_compute in body "shared_default_member_init()".
Eval vm_compute in body "rethrow()".
