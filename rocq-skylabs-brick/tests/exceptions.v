(*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)
Require Import skylabs.prelude.base.
Require Import skylabs.lang.cpp.parser.
Require Import skylabs.lang.cpp.parser.plugin.cpp2v.
Require Import skylabs.lang.cpp.syntax.supported.
Require skylabs.lang.cpp.syntax.typed.

(** * Exceptions in the AST

cpp2v prints <<throw e>> as [Ethrow], <<throw;>> as [Erethrow], and
<<try B catch ... H>> as [Stry] with a [Hcatch] or [Hcatch_all] for each
handler. It also prints the deallocation function that Clang selected for an
exception in the initialization of a new-expression ([Enew]), and three facts in the ABI
record.

This file shows the printed forms, and the verdict of [supported.report]
for the functions that use them. [throw] has no rule in the program logic.
The rule [wp_try] gives [try] the meaning of its try-block: see
[tests/supported_report.v]. *)

#[check_types]
cpp.prog source flags "-std=c++20 --target=x86_64-linux-gnu" prog cpp:{{
struct E {
  int code;
  E(int);
  E(const E &);
  ~E();
};
struct T { int v; };
struct U {
  U();
  U(const U &);
  template <typename V> U(V &&);
};
struct B { int i : 4; };

void throw_int(int x) { throw x; }
void throw_class(int x) { throw E(x); }
void throw_local(int x) { E e(x); throw e; }
void throw_outer(int x) { E e(x); try { throw e; } catch (int) { } }
void throw_copy(int x) { E e(x); throw E{e}; }
void throw_template() { U u; throw u; }
void throw_bitfield(B &b, bool c) { (c ? b.i : throw 1) = 3; }

int typed(int x) {
  try { throw_int(x); } catch (int e) { return e; }
  return 0;
}
int by_reference(int x) {
  try { throw_class(x); } catch (const E &e) { return e.code; }
  return 0;
}
int by_value(int x) {
  try { throw_class(x); } catch (E e) { return e.code; }
  return 0;
}
int by_value_trivial(int x) {
  try { throw T{x}; } catch (T t) { return t.v; }
  return 0;
}
int catch_all(int x) {
  try { throw_int(x); } catch (...) { return 1; }
  return 0;
}
int rethrow(int x) {
  try { throw_int(x); } catch (...) { throw; }
  return 0;
}
int nested(int x) {
  try {
    try { throw_int(x); } catch (long) { return 1; }
  } catch (...) {
    try { throw; } catch (int e) { return e; }
  }
  return 0;
}

struct S {
  E e;
  S(int x) try : e(x) { e.code = 0; } catch (...) { }
};

E *new_class(int x) { return new E(x); }

int plain(int x) { return x; }
int calls(int x) { return typed(x); }
}}.

Definition body_of (tu : translation_unit) (n : name) : option Stmt :=
  match tu.(symbols) !! n with
  | Some (Ofunction f) =>
      match f.(f_body) with
      | Some (Impl s) => Some s
      | _ => None
      end
  | Some (Oconstructor c) =>
      match c.(c_body) with
      | Some (UserDefined b) => Some b.2
      | _ => None
      end
  | _ => None
  end.

(** ** [throw]

[Ethrow ty elide init]: [ty] is the type of the exception object, and [init]
initializes it. *)

(** A scalar. *)
Eval vm_compute in body_of source "throw_int(int)".

(** A class prvalue: it initializes the exception object, without a copy. *)
Eval vm_compute in body_of source "throw_class(int)".

(** A local variable. Clang selects the copy constructor (<<E>> has no move
    constructor). [Some "e"]: an implementation can omit the copy. *)
Eval vm_compute in body_of source "throw_local(int)".

(** A variable that is declared outside the innermost try-block: [None]. *)
Eval vm_compute in body_of source "throw_outer(int)".

(** The operand is a new object, which is a copy of [e]: [None]. An
    implementation cannot omit this copy. *)
Eval vm_compute in body_of source "throw_copy(int)".

(** Clang selects an instance of the constructor template, which is not a copy
    or move constructor: also [Some "u"]. *)
Eval vm_compute in body_of source "throw_template()".

(** An operand of a conditional operator that gives a bit-field. *)
Eval vm_compute in body_of source "throw_bitfield(B&, bool)".

(** ** [try]

[Stry fn_try body handlers]. *)

(** A handler with a variable: [Hcatch (Some "e") "int" None]. *)
Eval vm_compute in body_of source "typed(int)".

(** A handler that binds a reference: the type is a reference type, and
    there is no initializer. *)
Eval vm_compute in body_of source "by_reference(int)".

(** A handler that copies a class: the initializer is the call of the copy
    constructor on [Eopaque_ref 0], the exception object. *)
Eval vm_compute in body_of source "by_value(int)".

(** As above for a trivial copy constructor, which Clang's AST does not
    keep. *)
Eval vm_compute in body_of source "by_value_trivial(int)".

(** <<catch (...)>> is [Hcatch_all]. *)
Eval vm_compute in body_of source "catch_all(int)".

(** <<throw;>> is [Erethrow]. *)
Eval vm_compute in body_of source "rethrow(int)".

(** [Stry] in a try-block and in a handler. *)
Eval vm_compute in body_of source "nested(int)".

(** The function-try-block of a constructor is [Stry true]. The member
    initializers are not in it. *)
Eval vm_compute in body_of source "S::S(int)".

(** ** The deallocation function of a new-expression

The last argument of [Enew]: <<operator delete>>, called with the size. *)
Eval vm_compute in body_of source "new_class(int)".

(** The type checker compares the type of the deallocation function with the
    implicit arguments and with the allocation function. It accepts the
    deallocation functions that Clang selects for the usual, placement,
    aligned, sized, variadic and template forms, and with a default argument. *)
#[check_types]
cpp.prog new_forms flags "-std=c++20 --target=x86_64-linux-gnu" prog cpp:{{
namespace std {
using size_t = decltype(sizeof(0));
enum class align_val_t : size_t {};
struct nothrow_t { };
extern const nothrow_t nothrow;
struct destroying_delete_t { };
}
void *operator new(std::size_t, const std::nothrow_t &) noexcept;
void *operator new[](std::size_t, const std::nothrow_t &) noexcept;
void operator delete(void *, const std::nothrow_t &) noexcept;
void operator delete[](void *, const std::nothrow_t &) noexcept;
void *operator new(std::size_t, std::align_val_t, const std::nothrow_t &) noexcept;
void operator delete(void *, std::align_val_t, const std::nothrow_t &) noexcept;
void *operator new(std::size_t, void *) noexcept;
void operator delete(void *, void *) noexcept;

struct N { N(); N(int); };
N *nothrow() { return new (std::nothrow) N(1); }
int *array(int n) { return new int[n]; }
N *array_nothrow() { return new (std::nothrow) N[2]{1}; }
N *reserved(void *p) { return new (p) N(1); }

struct alignas(64) O { O(); O(int); };
O *over() { return new O(1); }
O *over_array() { return new O[2]; }
O *over_nothrow() { return new (std::nothrow) O(1); }
N *align_argument() { return new (std::align_val_t(32)) N(1); }

struct Destroying {
  Destroying(int);
  void *operator new(std::size_t);
  void operator delete(void *);
  void operator delete(Destroying *, std::destroying_delete_t);
};
Destroying *destroying() { return new Destroying(1); }
struct Variadic {
  Variadic(int);
  void *operator new(std::size_t, ...);
  void operator delete(void *, ...);
};
Variadic *variadic() { return new (1, 2) Variadic(1); }
Variadic *variadic_none() { return new Variadic(1); }
struct Template {
  Template(int);
  template <class T> void *operator new(std::size_t, T);
  template <class T> void operator delete(void *, T);
};
Template *instance() { return new ('c') Template(1); }
struct Default {
  Default(int);
  void *operator new(std::size_t, int = 3);
  void operator delete(void *, int);
};
Default *default_argument() { return new Default(1); }
struct alignas(64) Member {
  Member(int);
  void *operator new(std::size_t, std::align_val_t, const int);
  void operator delete(void *, std::align_val_t, int);
};
Member *member() { return new (4) Member(1); }
struct Sized {
  Sized(int);
  void *operator new(std::size_t);
  void operator delete(void *, std::size_t);
};
Sized *sized() { return new Sized(1); }

typedef int I1 __attribute__((aligned(1)));
struct Aligned {
  Aligned(int);
  void *operator new(std::size_t, I1 *);
  void operator delete(void *, int *);
};
Aligned *typedef_alignment(I1 *p) { return new (p) Aligned(1); }
typedef int IA __attribute__((may_alias));
struct Attribute {
  Attribute(int);
  void *operator new(std::size_t, int *);
  void operator delete(void *, IA *);
};
Attribute *typedef_attribute(int *p) { return new (p) Attribute(1); }
typedef void *Pointer __attribute__((may_alias));
struct AttributedPointer {
  AttributedPointer(int);
  void operator delete(Pointer);
};
AttributedPointer *attributed_pointer() { return new AttributedPointer(1); }

struct alignas(64) Reference {
  Reference(int);
  void *operator new(std::size_t, const std::align_val_t &);
  void *operator new(std::size_t, const std::align_val_t &, int);
  void operator delete(void *, const std::align_val_t &);
  void operator delete(void *, const std::align_val_t &, int);
};
Reference *reference() { return new Reference(1); }
Reference *reference_placement() { return new (3) Reference(1); }
struct alignas(64) Ellipsis {
  Ellipsis(int);
  void *operator new(std::size_t, ...);
  void operator delete(void *, ...);
};
Ellipsis *ellipsis() { return new (1) Ellipsis(1); }
}}.

(** Clang passes the alignment as a value, not as a reference: unsupported. *)
Eval vm_compute in (body_of new_forms "reference()", body_of new_forms "reference_placement()").

Section check_cleanup.
  #[local] Definition new_int (ps : list type) (es : list Expr) (r : type)
      (ds : list type) (pass_size pass_align : bool) : Expr :=
    Enew ("allocate"%cpp_name, core.Tfunction (FunctionType (Tptr Tvoid) (Tulong :: ps)))
      es (new_form.Allocating false) Tint None None
      (Some (new_cleanup.mk
               ("deallocate"%cpp_name, core.Tfunction (FunctionType r (Tptr Tvoid :: ds)))
               pass_size pass_align)).
  #[local] Definition accepts (e : Expr) : bool :=
    if trace.runO (typed.decltype.of_expr source e) then true else false.

  Goal accepts (new_int [] [] Tvoid [] false false) = true.
  Proof. vm_compute. reflexivity. Qed.
  Goal accepts (new_int [] [] Tvoid [Tulong] true false) = true.
  Proof. vm_compute. reflexivity. Qed.
  Goal accepts (new_int [Tint] [Eint 1 Tint] Tvoid [Tint] false false) = true.
  Proof. vm_compute. reflexivity. Qed.

  (** An argument that the function does not have, a parameter without an
      argument, a result that is not [void], and a type that is not the type of
      a function. *)
  Goal accepts (new_int [] [] Tvoid [] true false) = false.
  Proof. vm_compute. reflexivity. Qed.
  Goal accepts (new_int [] [] Tvoid [] false true) = false.
  Proof. vm_compute. reflexivity. Qed.
  Goal accepts (new_int [] [] Tvoid [Tulong] false false) = false.
  Proof. vm_compute. reflexivity. Qed.
  Goal accepts (new_int [Tint] [Eint 1 Tint] Tvoid [] false false) = false.
  Proof. vm_compute. reflexivity. Qed.
  Goal accepts (new_int [] [] Tint [] false false) = false.
  Proof. vm_compute. reflexivity. Qed.

  (** A deallocation function that cannot take the argument for the ellipsis
      of the allocation function. *)
  #[local] Definition new_variadic (ar : function_arity) : Expr :=
    Enew ("allocate"%cpp_name,
           core.Tfunction (FunctionType (ft_arity := Ar_Variadic) (Tptr Tvoid) [Tulong]))
      [Eint 1 Tint] (new_form.Allocating false) Tint None None
      (Some (new_cleanup.mk
               ("deallocate"%cpp_name,
                 core.Tfunction (FunctionType (ft_arity := ar) Tvoid [Tptr Tvoid]))
               false false)).
  Goal accepts (new_variadic Ar_Variadic) = true.
  Proof. vm_compute. reflexivity. Qed.
  Goal accepts (new_variadic Ar_Definite) = false.
  Proof. vm_compute. reflexivity. Qed.

  (** An aligned allocation function without the alignment parameter. *)
  Goal accepts
      (Enew ("allocate"%cpp_name, core.Tfunction (FunctionType (Tptr Tvoid) [Tulong]))
         [] (new_form.Allocating true) Tint None None None) = false.
  Proof. vm_compute. reflexivity. Qed.
End check_cleanup.

(** The type checker accepts only the type of the operand as the type of the
    exception object, and rejects the types that no handler can have
    (<https://eel.is/c++draft/except.handle#1>). *)
#[check_types]
cpp.prog operands flags "-std=c++20 --target=x86_64-linux-gnu" prog cpp:{{
enum Plain { A };
enum class Scoped : char { B };
struct Aggregate { int i; };
typedef int I1 __attribute__((aligned(1)));
void f();
void plain() { throw A; }
void scoped(const Scoped &x) { throw x; }
void null() { throw nullptr; }
void array() { static const int a[3] = {}; throw a; }
void function() { throw f; }
void volatile_int(volatile int &x) { throw x; }
void member_pointer(int Aggregate::*p) { throw p; }
void typedef_alignment(I1 *p) { throw *p; }
void const_pointer(const char *const p) { throw p; }
void conditional(bool b) { throw b ? 1 : 'c'; }
void aggregate() { throw Aggregate{1}; }
void const_class(const Aggregate &x) { throw x; }
void closure() { throw [](int x) { return x; }; }
using Array = int[3];
typedef int IA __attribute__((may_alias));
extern const Array const_array;
struct Low { I1 m; };
extern Low low;
extern IA attribute;
void address_of_const_array() { throw &const_array; }
void address_of_aligned() { throw &low.m; }
void address_of_attribute() { throw &attribute; }
void row(const int (&a)[2][3]) { throw a; }
int *redeclared();
void result() { throw redeclared(); }
IA *redeclared() { return nullptr; }
void unary_plus(int *p) { throw +p; }
using CA = const Aggregate;
int CA::*member();
void member_of_const() { throw member(); }
int Aggregate::*member() { return nullptr; }
struct Copy { Copy(const Copy &); };
typedef Copy CopyA __attribute__((may_alias));
void typedef_handler() { try { f(); } catch (CopyA x) { } }
typedef void VoidA __attribute__((may_alias));
struct Delete {
  Delete();
  VoidA operator delete(void *);
};
Delete *void_typedef() { return new Delete; }
void handlers() {
  try { f(); }
  catch (Plain) { } catch (const Scoped &) { } catch (int *const &) { }
  catch (const Aggregate) { } catch (int x) { } catch (int Aggregate::*p) { }
  catch (void (*)()) { } catch (int (&)[3]) { } catch (volatile int &) { }
}
}}.

Section check_exceptions.
  #[local] Definition accepts_stmt (s : Stmt) : bool :=
    let env := (typed.decltype.tu_to_ext source, Tvoid, None, []) in
    if trace.runO (readerT.run (typed.decltype.internal.check_stmt s) env)
    then true else false.
  #[local] Definition handler (t : type) : Stmt :=
    Stry false (Sseq []) [Hcatch None t None (Sseq [])].

  Goal accepts_stmt (Sexpr (Ethrow (Tptr Tint) None (Ecast (Cnull2ptr (Tptr Tint)) Enull))) = true.
  Proof. vm_compute. reflexivity. Qed.
  Goal accepts_stmt (Sexpr (Ethrow (Tptr Tvoid) None (Ecast (Cnull2ptr (Tptr Tint)) Enull))) = false.
  Proof. vm_compute. reflexivity. Qed.
  Goal accepts_stmt (Sexpr (Ethrow Tvoid None Erethrow)) = false.
  Proof. vm_compute. reflexivity. Qed.

  Goal List.map (fun t => accepts_stmt (handler t)) [Tint; Tref Tint; Tptr Tvoid] = [true; true; true].
  Proof. vm_compute. reflexivity. Qed.
  (** [E] is a class: its handler needs an initializer. *)
  Goal List.map (fun t => accepts_stmt (handler t))
      [Trv_ref Tint; Tvoid; Tarray Tint 3; Tnamed "E"%cpp_name] = [false; false; false; false].
  Proof. vm_compute. reflexivity. Qed.
End check_exceptions.

(** <<__attribute__((cleanup(f)))>> on the variable of a handler: BRiCk has no
    call of [f] at the end of a scope. *)
cpp.prog cleanup_attribute flags "-std=c++20 --target=x86_64-linux-gnu" prog cpp:{{
void clean(int *);
void f() { try { throw 1; } catch ([[gnu::cleanup(clean)]] int e) { } }
}}.
Eval vm_compute in body_of cleanup_attribute "f()".

(** ** The ABI record

Its last three fields are [exceptions], [unwind] and [exn_alignment]. With
<<-fno-exceptions>>, [exceptions] and [unwind] are [false], and a
new-expression has no deallocation function. *)
cpp.prog no_exceptions flags "-std=c++20 --target=x86_64-linux-gnu -fno-exceptions" prog cpp:{{
struct E { E(int); };
E *new_class(int x) { return new E(x); }
}}.

Eval vm_compute in (source.(abi), no_exceptions.(abi)).
Eval vm_compute in body_of no_exceptions "new_class(int)".

(** With <<-fexceptions -fno-cxx-exceptions>>, the compiler rejects <<throw>>
    and <<try>>, but the functions run the cleanup. With
    <<-fignore-exceptions>>, it is the opposite. *)
cpp.prog only_cleanup flags "-std=c++20 --target=x86_64-linux-gnu -fexceptions -fno-cxx-exceptions" prog cpp:{{
struct E { E(int); };
E *new_class(int x) { return new E(x); }
}}.
cpp.prog ignored flags "-std=c++20 --target=x86_64-linux-gnu -fignore-exceptions" prog cpp:{{
int f(int x) { try { throw x; } catch (...) { return 1; } return 0; }
}}.

Eval vm_compute in
  List.map (fun tu => (tu.(abi).(abi.exceptions), tu.(abi).(abi.unwind)))
    [source; no_exceptions; only_cleanup; ignored].
Eval vm_compute in body_of only_cleanup "new_class(int)".

(** ** Verdicts

A function with a [throw] that is not in a handler is unsupported. Any other
function with [try] is partial, also if a handler has a [throw], as in
[rethrow]: its proof uses the try-block only. A function that only calls one
of them is supported: its proof uses the specification of the callee. *)
Eval vm_compute in
  List.map (fun e => (report.input e, report.status e, report.unsupported e, report.partial e))
    (report.run source
       [ "throw_int(int)"; "throw_class(int)"; "throw_local(int)"; "typed(int)"
       ; "by_reference(int)"; "by_value(int)"; "catch_all(int)"; "rethrow(int)"
       ; "nested(int)"; "S::S(int)"; "plain(int)"; "calls(int)" ]%pstring).

(** ** Notations

The bodies as [code_notations.v] prints them. *)
Require Import skylabs.lang.cpp.code_notations.

Definition show (n : name) : Stmt := default Sbreak (body_of source n).
Arguments show _%_cpp_name.

Eval vm_compute in show "throw_local(int)".
Eval vm_compute in show "nested(int)".
Eval vm_compute in show "by_reference(int)".
Eval vm_compute in show "S::S(int)".
