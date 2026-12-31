(*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)
Require Import skylabs.prelude.base.
Require Import skylabs.lang.cpp.syntax.
Require Import skylabs.lang.cpp.parser.
Require Import skylabs.lang.cpp.parser.plugin.cpp2v.

(** * Structured bindings with static or thread storage duration

A structured binding declaration with <<static>> has one hidden variable (an
object or a reference), and one with <<thread_local>> has one for each thread
(<https://eel.is/c++draft/dcl.struct.bind#1>). It is initialized once:
before control reaches the declaration for a constant initialization
(<https://eel.is/c++draft/basic.start.static#2>), and the first time control
passes through the declaration for a dynamic one
(<https://eel.is/c++draft/stmt.dcl#3>). [Ddecompose] makes a new object each
time, so it cannot stand for such a declaration: with it, two calls of
[s_value] below both return 1, and C++ returns 1 and then 2.

BRiCk has no form for such a declaration. cpp2v prints its initializer as
[Eunsupported], so that no rule runs the declaration, and also each use of its
bindings. Structured bindings with automatic storage duration do not change. *)

cpp.prog source flags "-std=c++20 --target=x86_64-linux-gnu" prog cpp:{{
struct Pair { int a; int b; };

int s_value() { static auto [x, y] = Pair{0, 0}; return ++x; }
int s_ref(Pair &p) { static auto &[x, y] = p; return ++x; }
int s_thread() { thread_local auto [x, y] = Pair{0, 0}; return ++x; }
int s_for() {
  int r = 0;
  for (static auto [x, y] = Pair{0, 3}; x < y; ++x) ++r;
  return r;
}

// The default member initializer of [D] is printed in [h], which does not run
// the declaration of the binding <<x>>. C++: [h] returns 43.
struct One { int a; };
auto build() { static auto [x] = One{43}; struct D { int a = x; }; return D{}; }
int h(int x) { return decltype(build()){}.a; }

// Namespace scope.
thread_local auto [tx] = One{1};
auto [gx] = One{2};
int *t_addr() { return &tx; }
int *g_addr() { return &gx; }

int a_value() { auto [x, y] = Pair{0, 0}; return ++x; }
int a_ref(Pair &p) { auto &[x, y] = p; return ++x; }
}}.

Definition body_of (n : name) : option Stmt :=
  match source.(symbols) !! n with
  | Some (Ofunction f) =>
      match f.(f_body) with
      | Some (Impl s) => Some s
      | _ => None
      end
  | _ => None
  end.

(** The initializers of the structured binding declarations of a statement. *)
Fixpoint decomposed (s : Stmt) : list Expr :=
  match s with
  | Sseq ss => flat_map decomposed ss
  | Sdecl ds =>
      flat_map (fun d => if d is Ddecompose e _ _ then [e] else []) ds
  | Sfor (Some init) _ _ _ _ => decomposed init
  | _ => []
  end.

Definition inits (n : name) : list Expr :=
  if body_of n is Some s then decomposed s else [].

Definition refused (ty : type) : Expr :=
  Eunsupported "structured binding declaration with static or thread storage duration" ty.

(** Static and thread storage duration: the initializer is unsupported. *)
Goal inits "s_value()" = [refused "Pair"].
Proof. vm_compute. reflexivity. Qed.

Goal inits "s_ref(Pair&)" = [refused "Pair&"].
Proof. vm_compute. reflexivity. Qed.

Goal inits "s_thread()" = [refused "Pair"].
Proof. vm_compute. reflexivity. Qed.

Goal inits "s_for()" = [refused "Pair"].
Proof. vm_compute. reflexivity. Qed.

(** The uses of the bindings are unsupported. *)
Definition refused_use : Expr :=
  Eunsupported "structured binding with static or thread storage duration" "int&".

Goal body_of "t_addr()" = Some (Sseq [Sreturn (Some (Eaddrof refused_use))]).
Proof. vm_compute. reflexivity. Qed.

Goal body_of "g_addr()" = Some (Sseq [Sreturn (Some (Eaddrof refused_use))]).
Proof. vm_compute. reflexivity. Qed.

(** The check for unsupported parts finds these declarations. *)
Goal (fun n => if body_of n is Some s then has_unsupportedS s else false)
       <$> ["s_value()"; "s_ref(Pair&)"; "s_thread()"; "s_for()"; "h(int)"; "a_value()"; "a_ref(Pair&)"]%cpp_name
     = [true; true; true; true; true; false; false].
Proof. vm_compute. reflexivity. Qed.

(** In [h], the use of the binding <<x>> is not the parameter <<x>>. *)
Eval vm_compute in body_of "h(int)".

(** Automatic storage duration: the declarations are as before. *)
Eval vm_compute in body_of "s_value()".
Eval vm_compute in body_of "a_value()".
Eval vm_compute in inits "a_ref(Pair&)".
