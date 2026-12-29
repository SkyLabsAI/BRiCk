(*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)
Require Import skylabs.lang.cpp.syntax.
Require Import skylabs.lang.cpp.syntax.typed.
Require Import skylabs.lang.cpp.parser.
Require Import skylabs.lang.cpp.parser.plugin.cpp2v.

(** * The types of expressions in [type_of] *)

#[local] Definition S : type := Tnamed "S".
(** <<using M = int S::*;>> *)
#[local] Definition M : type := Tmember_pointer S Tint.
(** <<using F = int(int);>> *)
#[local] Definition F : type := core.Tfunction (FunctionType Tint [Tint]).

(** ** [type_of] on prvalues with cv-qualifiers

    The pointer that <<S *const p();>> returns has the type <<S *>>
    (https://www.eel.is/c++draft/expr.type#2). *)

#[check_types]
cpp.prog const_pointers flags "-std=c++20 -Wno-everything" prog cpp:{{
struct S { int n; int &r; int b : 3; int f(int); int c() const; virtual int v(); };
typedef int F(int);
using M = int S::*;
using MF = int (S::*)(int);
S *const p();
S *volatile vp();
const S *const cp();
F *const fp();
const M m();
const MF mf();

int member() { return p()->n + vp()->n + cp()->n + (*p()).n + p()[0].n; }
int member_ref() { return p()->r; }
int bitfield() { return p()->b; }
int *address() { return &p()->n; }
void assign() { p()->n = 1; ++p()->n; p()->b = 1; }
int member_call() { return p()->f(1) + p()->v() + cp()->c(); }
int call() { return fp()(1) + (*fp())(1); }
int member_pointer(S &s) { return s.*m() + p()->*m(); }
int member_pointer_call(S &s) { return (s.*mf())(1) + (p()->*mf())(1); }
/* The condition of a loop. */
void loops() { while (p()->n) {} while (fp()(1)) {} }
}}.

Section type_of.
  #[local] Definition call (t : type) : Expr :=
    Ecall (Ecast Cfun2ptr (Eglobal "g" (core.Tfunction (FunctionType t [])))) [].

  (** The rules for calls use the cv-qualifiers of the return type. *)
  Goal exprtype_of_expr (call (Tconst (Tptr S))) = (Prvalue, Tconst (Tptr S)).
  Proof. reflexivity. Qed.

  Goal Forall (fun cv =>
    let p := call (Tqualified cv (Tptr S)) in
    exprtype_of_expr (core.Emember true p (Nid "n") false Tint) = (Lvalue, Tint) /\
    exprtype_of_expr (Ebitfield true p "b" Tint) = (Lvalue, Tint) /\
    exprtype_of_expr (Ecall (call (Tqualified cv (Tptr F))) [Eint 1 Tint]) = (Prvalue, Tint))
    [QM; QC; QV; QCV].
  Proof. repeat constructor. Qed.

  (** The member has the cv-qualifiers of the pointee. *)
  Goal exprtype_of_expr
      (core.Emember true (call (Tconst (Tptr (Tconst S)))) (Nid "n") false Tint) =
    (Lvalue, Tconst Tint).
  Proof. reflexivity. Qed.

  (** A call through a pointer to a member function. *)
  Goal exprtype_of_expr
      (Emember_call false (inr (call (Tconst (Tmember_pointer S F)))) (Evar "s" (Tref S))
        [Eint 1 Tint]) =
    (Prvalue, Tint).
  Proof. reflexivity. Qed.

  (** An lvalue of pointer type, without [Cl2r], is not a valid operand. *)
  Goal decltype.of_expr (core.Emember true (Evar "p" (Tptr S)) (Nid "n") false Tint) = None.
  Proof. reflexivity. Qed.
End type_of.
