(*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)
Require Import skylabs.prelude.base.
Require Import skylabs.lang.cpp.syntax.
Require Import skylabs.lang.cpp.syntax.supported.
Require Import skylabs.lang.cpp.parser.plugin.cpp2v.

(** * Variable-length arrays in operands that are not evaluated

    Clang does not evaluate the operands of <<sizeof>>, <<alignof>> and
    <<noexcept>>. In C++, GCC evaluates the bounds of variable-length arrays in
    them, if the bounds have side effects
    (<https://github.com/SkyLabsAI/BRiCk/issues/793>). See [syntax/vla.v]. *)

cpp.prog source flags "-std=c++20 --target=x86_64-linux-gnu -Wno-vla-cxx-extension -Wno-unevaluated-expression -Wno-deprecated-volatile -Wno-unused-value" prog cpp:{{
template<unsigned long N> struct S { char c[N]; };
template<unsigned long N> void tf() {}
int call();
struct V { int a; };

// The functions of the issue. They return 1 with Clang 22.1.8, and 2 with
// GCC 9.4, 14 and 15.2.
int f() { int n = 1; unsigned long k = sizeof(sizeof(int[n++])); return n; }
int g() { int n = 1; unsigned long k = alignof(int[n++]); return n; }
int h() { int n = 1; bool k = noexcept(sizeof(int[n++])); return n; }
int i() { int n = 1; unsigned long k = sizeof(int[sizeof(int ( *)[n++])]); return n; }
int in_decltype() { int n = 1; unsigned long k = sizeof(decltype(sizeof(int[n++]))); return n; }

// Other operands that lose the array, with the same results.
int template_arg() { int n = 1; unsigned long k = sizeof(S<sizeof(int ( *)[n++])>); return n; }
int type_trait() { int n = 1; unsigned long k = sizeof(__is_same(decltype(sizeof(int[n++])), int)); return n; }
int in_cast() { int n = 1; unsigned long k = sizeof((decltype(sizeof(int[n++])))0); return n; }
int unsupported() { int n = 1; unsigned long k = sizeof(__builtin_constant_p(sizeof(int ( *)[n++]))); return n; }
int in_alignof() { int n = 1; unsigned long k = alignof(decltype(sizeof(int[n++]))); return n; }
int capture() { int n = 1; unsigned long k = sizeof([x = sizeof(sizeof(int[n++]))] { return x; }); return n; }

// The evaluation does not reach the operand. The results are the same.
int unreached_and() { int n = 1; bool k = false && sizeof(sizeof(int[n++])); return n; }
int unreached_if() { int n = 1; unsigned long k = true ? 0 : alignof(int[n++]); return n; }

// Outside such an operand, with the same results.
int decl_type() { int n = 1; decltype(sizeof(int[n++])) k = 0; return n; }
int decl_array() { int n = 1; int a[sizeof(int ( *)[n++])]; return n; }
int decl_typedef() { int n = 1; typedef decltype(sizeof(int[n++])) T; return n; }
int decl_assert() { int n = 1; static_assert(sizeof(int ( *)[n++]) == 8); return n; }
int stmt_call() { int n = 1; tf<sizeof(int ( *)[n++])>(); return n; }
int stmt_if() { int n = 1; if (__is_same(decltype(sizeof(int[n++])), int)) return 0; return n; }
int stmt_while() { int n = 1; while (false && sizeof(sizeof(int[n++]))) {} return n; }
int stmt_pragma() { int n = 1; _Pragma("GCC unroll sizeof(int ( *)[n++])") for (;false;) {} return n; }
int stmt_asm() { int n = 1; asm volatile("" :: "r"((decltype(sizeof(int[n++])))0)); return n; }
struct Init { unsigned long a; int b; Init(int n) : a(sizeof(decltype(sizeof(int[n++])))), b(n) {} };
int member_init() { return Init(1).b; }
template<unsigned long N> using Alias = V;
struct Derived : V { Derived(int &n) : Alias<sizeof(int ( *)[n++])>() {} };
int base_init() { int n = 1; Derived d(n); return n; }

// Places that need care: an empty range, a [case] label after another one, and
// a jump into a loop. The results are the same.
struct Empty { int *begin() const { return nullptr; } int *end() const { return nullptr; } };
int range_for() { int n = 1; for (decltype(sizeof(int[n++])) x : Empty()) {} return n; }
int case_label() { int n = 1; switch (n) { case 1: n = 1; case sizeof(int ( *)[n++]): ; } return n; }
int jump() { int n = 1; goto L; while (false && sizeof(sizeof(int[n++]))) { L: ; } return n; }

// Two bounds: the results are 1 and 3.
int two() { int n = 1; unsigned long k = sizeof(sizeof(int[n++]) + sizeof(int[sizeof(int ( *)[++n])])); return n; }

// GCC calls the function, and reads the volatile objects.
unsigned long bound_call() { return sizeof(int ( *)[call()]); }
unsigned long bound_volatile(volatile int n) { return sizeof(int ( *)[n]); }
bool noexcept_volatile(volatile int n) { return noexcept(sizeof(int[n])); }
unsigned long bound_volatile_class(volatile V *v, int n) { return sizeof(int ( *)[( *v, n)]); }

// Without a side effect, GCC does not evaluate the bound. For example,
// [bound_div(0)] has no undefined behavior.
unsigned long bound_var(int n) { return sizeof(int ( *)[n]); }
unsigned long bound_align(int n) { return alignof(int[n]); }
bool bound_noexcept(int n) { return noexcept(sizeof(int[n])); }
unsigned long bound_nested(int n) { return sizeof(int[sizeof(int ( *)[n])]); }
unsigned long bound_div(int n) { return sizeof(sizeof(int[1 / n])); }

// GCC evaluates the bounds in the type of [q] where [q] is declared. The result
// is 2 with the two compilers.
int variable() { int n = 1; int ( *q)[n++] = nullptr; unsigned long k = sizeof(sizeof(*q)); return n; }

// The body of a lambda is the body of another function. The result is 1. The
// static variable prevents an implicit [constexpr], which cpp2v refuses.
int lambda_body() { int n = 1; unsigned long k = sizeof([&] { static int s; return sizeof(int[n++]); }); return n; }

// The rules refuse these functions, but GCC and Clang agree. Only the declaration
// of the typedef evaluates the bound, and the AST does not show the typedef. The
// second function does not reach the bound. The results are 8 and 1.
int uses_typedef() { int n = 1; typedef int A[n++]; return sizeof(A *); }
int dead_code() { int n = 1; if (n == 2) { unsigned long k = alignof(int[n++]); } return n; }

// Without variable-length arrays.
unsigned long ordinary(int *p) { return sizeof(int) + sizeof(S<3>) + sizeof(p[call()]) + alignof(S<3>); }
bool ordinary_noexcept() { return noexcept(call()); }
}}.

Definition body (tu : translation_unit) (n : name) : option Stmt :=
  if tu.(symbols) !! n is Some (Ofunction {| f_body := Some (Impl s) |}) then Some s else None.
Definition show_bodies (tu : translation_unit) (ns : list name) :=
  List.map (fun n => (n, body tu n)) ns.

(** ** The printed AST *)
Eval vm_compute in show_bodies source
  [ "f()"; "g()"; "h()"; "i()"; "in_decltype()" ]%cpp_name.
Eval vm_compute in show_bodies source
  [ "decl_type()"; "decl_typedef()"; "stmt_call()"; "two()"; "bound_volatile(int)"
  ; "bound_noexcept(int)"; "variable()"; "lambda_body()"; "ordinary_noexcept()" ]%cpp_name.
Eval vm_compute in
  List.map (fun n =>
      if source.(symbols) !! n is Some (Oconstructor {| c_body := Some (UserDefined (inits, _)) |})
      then inits else [])
    [ "Init::Init(int)"; "Derived::Derived(int&)" ]%cpp_name.

(** ** The premise of the rules

    [check n] is the expression <<alignof(char[b1][b2]...)>> that cpp2v prints
    before the body of [n], for the bounds in the source of the body. *)
Definition check (n : name) : option (type + Expr) :=
  if body source n is Some (Sseq [Sexpr (Ealignof op _); _]) then Some op else None.

Example refused :
  List.filter (fun n => negb (bool_decide (unevaluated_operand <$> check n = Some false)))
    [ "f()"; "g()"; "h()"; "i()"; "in_decltype()"
    ; "template_arg()"; "type_trait()"; "in_cast()"; "unsupported()"; "in_alignof()"
    ; "capture()"; "unreached_and()"; "unreached_if()"
    ; "decl_type()"; "decl_array()"; "decl_typedef()"; "decl_assert()"; "stmt_call()"
    ; "stmt_if()"; "stmt_while()"; "stmt_pragma()"; "stmt_asm()"; "range_for()"; "case_label()"; "jump()"
    ; "two()"; "bound_call()"; "bound_volatile(int)"; "noexcept_volatile(int)"
    ; "bound_volatile_class(volatile V*, int)"; "dead_code()" ]%cpp_name = [].
Proof. vm_compute. reflexivity. Qed.

Example not_refused :
  List.filter (fun n => negb (bool_decide (unevaluated_operand <$> check n = Some true)))
    [ "bound_var(int)"; "bound_align(int)"; "bound_noexcept(int)"; "bound_nested(int)"
    ; "bound_div(int)" ]%cpp_name = [].
Proof. vm_compute. reflexivity. Qed.

Example no_check :
  List.filter (fun n => negb (bool_decide (check n = None /\ body source n <> None)))
    [ "variable()"; "lambda_body()"; "uses_typedef()"; "member_init()"; "base_init()"
    ; "ordinary(int*)"; "ordinary_noexcept()" ]%cpp_name = [].
Proof. vm_compute. reflexivity. Qed.

(** The premise also refuses the operands that show the bound. *)
Example operand_refused :
  let n := Evar "n"%pstring Tint in
  let array := Tvariable_array Tint (Epostinc n Tint) in
  (unevaluated_operand (inl array),
   unevaluated_operand (inr (Esizeof (inl array) Tulong)),
   unevaluated_operand (inl (Tptr (Tvariable_array Tint (Ecast Cl2r n)))),
   unevaluated_operand (inr (Epostinc n Tint)))
  = (false, false, true, true).
Proof. reflexivity. Qed.

(** ** The support report *)
Definition show (e : supported.report.entry) :=
  (supported.report.resolved e, supported.report.status e,
   supported.report.unsupported e, supported.report.partial e).
Eval vm_compute in List.map show (supported.report.run source
  [ "f()"; "g()"; "h()"; "i()"; "in_decltype()"; "unreached_and()"; "decl_type()"
  ; "stmt_call()"; "Init::Init(int)"; "Derived::Derived(int&)"; "uses_typedef()"
  ; "bound_var(int)"; "bound_align(int)"; "bound_noexcept(int)"; "bound_nested(int)"
  ; "bound_div(int)"; "lambda_body()"; "ordinary(int*)"; "ordinary_noexcept()"
  ]%pstring).

(** ** A target where <<size_t>> is <<unsigned int>> *)
cpp.prog ilp32 flags "-std=c++20 --target=armv7-linux-gnueabihf -Wno-vla-cxx-extension" prog cpp:{{
int h() { int n = 1; bool k = noexcept(sizeof(int[n++])); return n; }
}}.
Eval vm_compute in show_bodies ilp32 ["h()"%cpp_name].
