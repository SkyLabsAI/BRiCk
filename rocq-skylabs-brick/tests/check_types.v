(*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)
Require Import skylabs.lang.cpp.syntax.
Require Import skylabs.lang.cpp.syntax.typed.
Require Import skylabs.lang.cpp.parser.
Require Import skylabs.lang.cpp.parser.plugin.cpp2v.

(** * Programs that the type checker accepts, and ASTs that it rejects

    [#[check_types]] fails if the type checker ([syntax/typed.v]) rejects one
    of the functions of the program. The rejected ASTs are written by hand,
    since they are not ASTs of C++ programs. *)

(** ** Statement expressions *)

#[check_types]
cpp.prog statement_expressions flags "-std=c++20 -Wno-everything" prog cpp:{{
struct S { int a; S(int); S(const S &); ~S(); };
struct Agg { int a; int b; };
typedef const Agg CAgg;
enum E { e0, e1 };
typedef int X __attribute__((aligned(16)));
void v();
int g(int);
const int const_int();
const S const_class();
int &ref();
const S &class_ref();
extern volatile int vol;
extern int arr[3];

int local() { return ({ int x = 3; x; }); }
int null_before() { return ({ ; int x = 3; x; }); }
int nested() { return ({ int x = ({ int y = 1; y; }); x + 1; }); }
int only_nested() { return ({ ({ 1; }); }); }
int assignment() { return ({ int x; x = 3; }); }
int as_argument() { return g(({ int y = 1; y; })); }
int as_condition() { if (({ bool b = true; b; })) return 1; return 0; }
int with_return(int n) { return ({ if (n) return 1; 3; }); }

/* The operand has qualifiers. */
int const_operand() { return ({ const int x = 3; x; }); }
int volatile_operand() { return ({ vol; }); }
int const_call() { return ({ const_int(); }); }
int const_cast_to_int() { return ({ static_cast<const int>(3); }); }
const char *pointer_to_const() { return ({ "ab"; }); }

/* Other types. */
E enumerator() { return ({ const E e = e1; e; }); }
double floating() { return ({ 1.5; }); }
decltype(nullptr) null_pointer() { return ({ nullptr; }); }
int reference() { return ({ ref(); }); }
int *array() { return ({ arr; }); }
int (*function())(int) { return ({ g; }); }
int aligned() { return ({ X x = 3; x; }); }

/* A class type. */
S class_copy() { return ({ S s(1); s; }); }
S class_const_copy() { return ({ const S s(1); s; }); }
S class_move() { return ({ S s(1); static_cast<S &&>(s); }); }
S class_prvalue() { return ({ S(1); }); }
S class_const_prvalue() { return ({ const_class(); }); }
S class_from_ref() { return ({ class_ref(); }); }
Agg aggregate() { return ({ CAgg{1, 2}; }); }
int class_member() { return ({ S(1); }).a; }

/* The type void, or no value. */
void void_call() { ({ v(); }); }
void void_return() { return ({ v(); }); }
void void_cast() { ({ (void)3; }); }
void empty() { ({ }); }
void null() { ({ ; }); }
void last_declaration() { ({ 1; int y; }); }
void last_typedef() { ({ 1; typedef int T; }); }
void last_block() { ({ 1; { 2; } }); }
void last_empty_block() { ({ 1; { } }); }
void last_if(int n) { ({ if (n) 1; else 2; }); }
void last_loop(int n) { ({ do n--; while (n); }); }

/* The last statement has labels or attributes. */
int label() { return ({ goto L; L: 3; }); }
int labels() { return ({ goto L; L: M: 3; }); }
int label_class() { return ({ goto L; L: S(3); }).a; }
void label_null() { ({ goto L; 3; L: ; }); }
void label_block() { ({ goto L; L: { 3; } }); }
int attribute() { return ({ [[likely]] g(3); }); }
int label_attribute() { return ({ goto L; L: [[likely]] g(3); }); }
void attribute_void() { ({ [[likely]] v(); }); }

/* cpp2v does not support local labels. */
int local_label() { return ({ __label__ L; goto L; L: 3; }); }

template <typename T> T instance(T t) { return ({ const T u = t; u; }); }
int instances() { return instance(3) + instance(S(3)).a; }
}}.

(** Since Clang 22, a null statement at the end of a statement expression gives
    it the type <<void>>. For earlier versions, it has no effect. *)
#[check_types]
cpp.prog last_null_statement flags "-Wno-everything" prog cpp:{{
void last_null() { ({ int x = 3; x; ; }); }
void last_nulls() { ({ int x = 3; x; ; ; }); }
void label_last_null() { ({ goto L; L: 3; ; }); }
}}.

Section reject.
  #[local] Definition type_of (e : Expr) : option decltype :=
    trace.runO (typed.decltype.of_expr empty e).

  #[local] Definition three : Stmt := Sexpr (Eint 3 Tint).
  #[local] Definition x : VarDecl := Dvar "x" Tint (Some (Eint 3 Tint)).

  (** [accepts ss t] and [rejects ss t]: the block [ss] can be, or cannot be, a
      statement expression of type [t]. *)
  #[local] Notation accepts ss t :=
    (type_of (Estmt (Sseq ss) t) = Some t) (only parsing).
  #[local] Notation rejects ss t :=
    (type_of (Estmt (Sseq ss) t) = None) (only parsing).

  Goal accepts [three] Tint. Proof. vm_compute. reflexivity. Qed.
  Goal rejects [three] Tbool. Proof. vm_compute. reflexivity. Qed.
  Goal rejects [three] Tvoid. Proof. vm_compute. reflexivity. Qed.
  (** The type of a statement expression is not a reference and has no
      cv-qualifiers. *)
  Goal rejects [three] (Tref Tint). Proof. vm_compute. reflexivity. Qed.
  Goal rejects [three] (Tconst Tint). Proof. vm_compute. reflexivity. Qed.
  (** The value of the last statement is a prvalue. *)
  Goal accepts [Sdecl [x]; Sexpr (Ecast Cl2r (Evar "x" Tint))] Tint.
  Proof. vm_compute. reflexivity. Qed.
  Goal rejects [Sdecl [x]; Sexpr (Evar "x" Tint)] Tint.
  Proof. vm_compute. reflexivity. Qed.
  (** Only the last statement has an effect on the type. *)
  Goal accepts [three; Sexpr (Ebool true)] Tbool. Proof. vm_compute. reflexivity. Qed.
  Goal rejects [three; Sexpr (Ebool true)] Tint. Proof. vm_compute. reflexivity. Qed.
  (** These statements do not have a value. *)
  Goal rejects [] Tint. Proof. vm_compute. reflexivity. Qed.
  Goal rejects [Sskip] Tint. Proof. vm_compute. reflexivity. Qed.
  Goal rejects [three; Sdecl [x]] Tint. Proof. vm_compute. reflexivity. Qed.
  Goal rejects [Sseq [three]] Tint. Proof. vm_compute. reflexivity. Qed.
  Goal rejects [Slabeled "L" (Sseq [three])] Tint. Proof. vm_compute. reflexivity. Qed.
  Goal rejects [three; Slabeled "L" Sskip] Tint. Proof. vm_compute. reflexivity. Qed.
  Goal rejects [Sif None None (Ebool true) three three] Tint.
  Proof. vm_compute. reflexivity. Qed.
  (** Labels and attributes do not change the type. *)
  Goal rejects [Slabeled "L" three] Tbool. Proof. vm_compute. reflexivity. Qed.
  Goal rejects [Sattr ["likely"%pstring] three] Tvoid. Proof. vm_compute. reflexivity. Qed.
  (** A null statement at the end: the two results are correct
      ([last_null_statement]). *)
  Goal accepts [three; Sskip; Sskip] Tint. Proof. vm_compute. reflexivity. Qed.
  Goal accepts [three; Sskip; Sskip] Tvoid. Proof. vm_compute. reflexivity. Qed.
  Goal rejects [three; Sskip; Sskip] Tbool. Proof. vm_compute. reflexivity. Qed.
  (** The statements of the block are checked. *)
  Goal rejects [Sexpr (Evar "x" Tint); three] Tint. Proof. vm_compute. reflexivity. Qed.
  (** The variables of the block are not visible after it. *)
  Goal type_of (Ecomma (Estmt (Sseq [Sdecl [x]]) Tvoid) (Evar "x" Tint)) = None.
  Proof. vm_compute. reflexivity. Qed.
End reject.
