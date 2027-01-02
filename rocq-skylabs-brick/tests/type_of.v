(*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)
Require Import skylabs.lang.cpp.syntax.
Require Import skylabs.lang.cpp.syntax.typed.
Require Import skylabs.lang.cpp.parser.
Require Import skylabs.lang.cpp.semantics.link_check.
Require Import skylabs.lang.cpp.parser.plugin.cpp2v.

(** * The cv-qualifiers in [normalize_type] and [type_of] *)

#[local] Definition S : type := Tnamed "S".
(** <<using M = int S::*;>> *)
#[local] Definition M : type := Tmember_pointer S Tint.
(** <<using F = int(int);>> *)
#[local] Definition F : type := core.Tfunction (FunctionType Tint [Tint]).

(** ** [normalize_type] on pointers to members

    A pointer to member is an object type, thus it can have cv-qualifiers, as a
    pointer. *)

Goal forall cv, normalize_type (Tqualified cv M) = tqualified cv M.
Proof. by destruct cv. Qed.
Goal normalize_type (Tptr (Tptr (Tconst M))) = Tptr (Tptr (Tconst M)).
Proof. reflexivity. Qed.
Goal normalize_type (Tconst (Tvolatile M)) = Tqualified QCV M.
Proof. reflexivity. Qed.
(** The elements of an array get its cv-qualifiers. *)
Goal normalize_type (Tconst (Tarray M 2)) = Tarray (Tconst M) 2.
Proof. reflexivity. Qed.
(** The type of a function does not have the top-level cv-qualifiers of a
    parameter, but it has all others. *)
Goal normalize_type (core.Tfunction (FunctionType (Tconst M) [Tconst M; Tptr (Tconst M)])) =
  core.Tfunction (FunctionType (Tconst M) [M; Tptr (Tconst M)]).
Proof. reflexivity. Qed.

(** *** Overloads

    cpp2v normalizes the function types and the parameter types in names. These
    overloads thus had one name, and the parser dropped both functions. *)
#[check_types]
cpp.prog overloads flags "-std=c++20 -Wno-everything" prog cpp:{{
struct S { int n; int f(int); };
using M = int S::*;
using MF = int (S::*)(int);
int h(M const **) { return 0; }
int h(M **) { return 1; }
int k(void ( *)(M const *)) { return 0; }
int k(void ( *)(M *)) { return 1; }
int l(const MF &) { return 0; }
int l(volatile MF &) { return 1; }
template <class T> struct X { int a; };
template <> struct X<void(M const *)> { char c[2]; };
X<void(M const *)> x;
X<void(M *)> y;
int calls(M const **p, M **q, void ( *f)(M const *), void ( *g)(M *)) {
  return h(p) + h(q) + k(f) + k(g);
}
}}.

#[local] Definition returns (tu : translation_unit) (n : name) (r : Z) : Prop :=
  match tu.(symbols) !! n with
  | Some (Ofunction f) => f.(f_body) = Some (Impl (Sseq [Sreturn (Some (Eint r Tint))]))
  | _ => False
  end.
#[local] Definition fn (n : ident) (t : type) : name :=
  core.Nfunction (Nglobal (Nid n)) (signature.plain [t]).
#[local] Definition callback (t : type) : type :=
  core.Tfunction (FunctionType Tvoid [Tptr t]).

Example overloads_kept : overloads.(dropped_symbols) = [].
Proof. vm_compute. reflexivity. Qed.

Example overloads_bodies :
  returns overloads (fn "h" (Tptr (Tptr (Tconst M)))) 0 /\
  returns overloads (fn "h" (Tptr (Tptr M))) 1 /\
  returns overloads (fn "k" (Tptr (callback (Tconst M)))) 0 /\
  returns overloads (fn "k" (Tptr (callback M))) 1.
Proof. repeat split; vm_compute; reflexivity. Qed.

(** The instances of a template are different types. *)
Example instances_kept :
  let size n :=
    match overloads.(types) !! n with
    | Some (Gstruct s) => Some s.(s_size)
    | _ => None
    end
  in
  let X t := Ninst (Nglobal (Nid "X")) [Atype (callback t)] in
  size (X (Tconst M)) = Some 2%N /\ size (X M) = Some 4%N.
Proof. split; vm_compute; reflexivity. Qed.

(** The same overloads in two translation units. *)
cpp.prog unit_const flags "-std=c++20" prog cpp:{{
struct S { int n; };
int h(int S::*const **) { return 0; }
}}.
cpp.prog unit_mut flags "-std=c++20" prog cpp:{{
struct S { int n; };
int h(int S::***) { return 1; }
}}.
Example overloads_linked : link_check [unit_const; unit_mut] = [].
Proof. vm_compute. reflexivity. Qed.

(** *** The type checker

    [same_type] compares normalized types, thus <<M **q = p;>> with
    <<M const **p>> is an error. *)

Section initialize.
  (** [initialize dt t]: <<dt x = e;>>, where [e] has the type [t]. *)
  #[local] Definition initialize (dt t : type) : option decltype :=
    let x := Dvar "x" dt (Some (Ecast (Cnoop t) (Eint 0 Tint))) in
    trace.runO (typed.decltype.of_expr empty (Estmt (Sseq [Sdecl [x]]) Tvoid)).

  Goal initialize (Tptr (Tptr M)) (Tptr (Tptr M)) = Some Tvoid.
  Proof. vm_compute. reflexivity. Qed.
  Goal initialize (Tptr (Tptr M)) (Tptr (Tptr (Tconst M))) = None.
  Proof. vm_compute. reflexivity. Qed.
  Goal initialize (Tptr (Tconst M)) (Tptr M) = Some Tvoid.
  Proof. vm_compute. reflexivity. Qed.
  Goal initialize (Tptr M) (Tptr (Tconst M)) = None.
  Proof. vm_compute. reflexivity. Qed.
End initialize.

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
  Goal exprtype_of_expr (call (Tconst M)) = (Prvalue, Tconst M).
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

(** ** Casts to an rvalue reference to a function type

    Such a cast is an lvalue
    (https://www.eel.is/c++draft/expr.static.cast#1). *)

#[check_types]
cpp.prog function_casts flags "-std=c++20 -Wno-everything" prog cpp:{{
typedef int F(int);
int f(int);
template <class T> T &&move(T &);

int calls() {
  return static_cast<F &&>(f)(1) + ((F &&)f)(1) + reinterpret_cast<F &&>(f)(1) +
    (*static_cast<F &&>(f))(1) + move(f)(1);
}
F *pointer() { return static_cast<F &&>(f); }
F *address() { return &static_cast<F &&>(f); }
F &reference() { return static_cast<F &&>(f); }
void loop() { while (static_cast<F &&>(f)(1)) {} }
}}.

Section casts.
  (** The AST of <<static_cast<t>(f)>>, for a reference [t] to the function type
      [F]. For the other types [t] below, it is not the AST of a C++ program:
      [decltype.of_expr] uses only [t]. *)
  #[local] Definition cast (t : type) : Expr :=
    Eexplicit_cast cast_style.static t (Ecast (Cnoop (Tref F)) (Eglobal "f" F)).

  Goal decltype.of_expr (cast (Trv_ref F)) = Some (Tref F).
  Proof. reflexivity. Qed.
  Goal decltype.of_expr (cast (Tref F)) = Some (Tref F).
  Proof. reflexivity. Qed.
  Goal exprtype_of_expr (Ecall (Ecast Cfun2ptr (cast (Trv_ref F))) [Eint 1 Tint]) =
    (Prvalue, Tint).
  Proof. reflexivity. Qed.
  (** Other casts to an rvalue reference are xvalues. *)
  Goal decltype.of_expr (cast (Trv_ref (Tptr F))) = Some (Trv_ref (Tptr F)).
  Proof. reflexivity. Qed.
  Goal decltype.of_expr (cast (Trv_ref (Tconst S))) = Some (Trv_ref (Tconst S)).
  Proof. reflexivity. Qed.
End casts.
