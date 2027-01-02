(*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)
Require Import skylabs.lang.cpp.parser.
Require Import skylabs.lang.cpp.parser.plugin.cpp2v.
Require Import skylabs.lang.cpp.semantics.link_check.

(** * Link-time checks

    Each test links units of a program with [link_check]. *)

Definition link_of (tu : translation_unit) (n : obj_name) : option link_info :=
  snd <$> List.find (fun p => bool_decide (p.1 = n)) tu.(symbol_links).

cpp.prog use_unit flags "-std=c++20 --target=x86_64-linux-gnu" prog cpp:{{
  extern int x;
  extern int arr[];
  int f(int);
  int g() { return f(x) + arr[0]; }
}}.

cpp.prog def_unit flags "-std=c++20 --target=x86_64-linux-gnu" prog cpp:{{
  int x = 1;
  int arr[2] = {1, 2};
  int f(int a) { return a; }
}}.

(** A matching pair: each declaration has a compatible definition, and the
    array declared without a bound is defined with one. *)
Example matching_pair : link_check [use_unit; def_unit] = [].
Proof. vm_compute. reflexivity. Qed.

Example matching_pair_reversed : link_check [def_unit; use_unit] = [].
Proof. vm_compute. reflexivity. Qed.

(** A missing definition. *)
Example missing_definitions :
  link_check [use_unit] =
    [Lmissing_definition "f(int)"; Lmissing_definition "x"; Lmissing_definition "arr"].
Proof. vm_compute. reflexivity. Qed.

(** A type mismatch: the declaration says <<long>>, the definition <<int>>. *)
cpp.prog long_unit flags "-std=c++20 --target=x86_64-linux-gnu" prog cpp:{{
  extern long x;
  long h() { return x; }
}}.

Example type_mismatch :
  link_check [long_unit; def_unit] = [Lsymbol_mismatch "x"].
Proof. vm_compute. reflexivity. Qed.

(** An under-aligned definition: the declaration assumes the alignment of
    <<int>>, while the definition is aligned to 1 byte. cpp2v prints its type
    as [Trealigned 1 Tint]. *)
cpp.prog aligned_use flags "-std=c++20 --target=x86_64-linux-gnu" prog cpp:{{
  extern int z;
  int read_z() { return z; }
}}.

cpp.prog underaligned_def flags "-std=c++20 --target=x86_64-linux-gnu" prog cpp:{{
  typedef int int1 __attribute__((aligned(1)));
  int1 z = 0;
}}.

Example underaligned_type :
  underaligned_def.(symbols) !! "z"%cpp_name =
    Some (Ovar (Trealigned 1 Tint) (global_init.Init (Eint 0 Tint))).
Proof. vm_compute. reflexivity. Qed.

Example underaligned_definition :
  link_check [aligned_use; underaligned_def] = [Lsymbol_mismatch "z"].
Proof. vm_compute. reflexivity. Qed.

(** Two units define an inline function differently. *)
cpp.prog inline_zero flags "-std=c++20 --target=x86_64-linux-gnu" prog cpp:{{
  inline int c() { return 0; }
}}.
cpp.prog inline_one flags "-std=c++20 --target=x86_64-linux-gnu" prog cpp:{{
  inline int c() { return 1; }
}}.

Example conflicting_definitions :
  link_check [inline_zero; inline_one] = [Lsymbol_mismatch "c()"].
Proof. vm_compute. reflexivity. Qed.

Example equal_definitions : link_check [inline_zero; inline_zero] = [].
Proof. vm_compute. reflexivity. Qed.

(** Two units disagree on a class. *)
cpp.prog class_int flags "-std=c++20 --target=x86_64-linux-gnu" prog cpp:{{
  struct S { int a; };
  S s;
}}.
cpp.prog class_long flags "-std=c++20 --target=x86_64-linux-gnu" prog cpp:{{
  struct S { long a; };
  extern S s;
  long get() { return s.a; }
}}.

Example class_mismatch :
  link_check [class_int; class_long] = [Ltype_mismatch "S"].
Proof. vm_compute. reflexivity. Qed.

(** Link names: cpp2v records the mangled name of each symbol. *)
Example mangled_name :
  li_symbol <$> link_of def_unit "f(int)"%cpp_name = Some "_Z1fi"%pstring.
Proof. vm_compute. reflexivity. Qed.

(** An alias and an ifunc take their storage or code from another symbol.
    cpp2v prints the alias [alias_v] as a definition with its own storage,
    so only its link information shows that its storage is that of [v]. The
    asm label of [w] gives it the link name of [v]. *)
cpp.prog redirects flags "-std=c++20 --target=x86_64-linux-gnu" prog cpp:{{
  int v = 0;
  extern int w __asm__("v");
  extern "C" int alias_v __attribute__((alias("v")));
  extern "C" int impl() { return 0; }
  extern "C" int ( *resolve())() { return impl; }
  extern "C" int chosen() __attribute__((ifunc("resolve")));
  int use() { return w + alias_v + chosen(); }
}}.

Example redirected_names :
  link_check [redirects] =
    [Lredirected "chosen" (LTifunc "resolve"); Lredirected "alias_v" (LTalias "v");
     Lmissing_definition "w"; Lmissing_definition "chosen";
     Llink_name_clash "v" "v" "w"].
Proof. vm_compute. reflexivity. Qed.

(** An asm label that both units give: the link names agree. *)
cpp.prog label_use flags "-std=c++20 --target=x86_64-linux-gnu" prog cpp:{{
  extern int counter __asm__("my_counter");
  int read() { return counter; }
}}.
cpp.prog label_def flags "-std=c++20 --target=x86_64-linux-gnu" prog cpp:{{
  extern int counter __asm__("my_counter");
  int counter = 0;
}}.
cpp.prog nolabel_def flags "-std=c++20 --target=x86_64-linux-gnu" prog cpp:{{
  int counter = 0;
}}.

Example same_label : link_check [label_use; label_def] = [].
Proof. vm_compute. reflexivity. Qed.

(** An asm label in one unit only: the linker does not bind the declaration
    to the definition of the other unit. *)
Example label_in_one_unit :
  link_check [label_use; nolabel_def] = [Llink_name_mismatch "counter"].
Proof. vm_compute. reflexivity. Qed.

(** SkyLabsAI/auto tests/unsound row 66 ([asm_label_weak_def]): unit b gives
    [g] the link name [f], so the linker uses unit a's [f] for calls to [g]. *)
cpp.prog row66_a flags "-std=c++23 --target=x86_64-linux-gnu" prog cpp:{{
  extern "C" int f() { return 0; }
}}.
cpp.prog row66_b flags "-std=c++23 --target=x86_64-linux-gnu" prog cpp:{{
  extern "C" int g() __asm__("f");
  extern "C" __attribute__((weak)) int g() { return 1; }
  void test() { if (g()) { while (true) { } } }
}}.

Example asm_label_weak_def :
  link_check [row66_a; row66_b] = [Llink_name_clash "f" "f" "g"].
Proof. vm_compute. reflexivity. Qed.

(** SkyLabsAI/auto tests/unsound row 67 ([mangled_extern_c_comdat]): the
    <<extern "C">> function [_Z1gv] has the link name of [g()]. *)
cpp.prog row67_a flags "-std=c++23 --target=x86_64-linux-gnu" prog cpp:{{
  extern "C" inline int _Z1gv() { return 0; }
  int ( *keep)() = _Z1gv;
}}.
cpp.prog row67_b flags "-std=c++23 --target=x86_64-linux-gnu" prog cpp:{{
  inline int g() { return 1; }
  void test() { if (g()) { while (true) { } } }
}}.

Example mangled_extern_c_comdat :
  link_check [row67_a; row67_b] =
    [Llink_name_clash "_Z1gv" "_Z1gv" "g()"; Lreserved_link_name "_Z1gv" "_Z1gv"].
Proof. vm_compute. reflexivity. Qed.

(** Internal linkage: each unit has its own [counter] and [helper()]. *)
cpp.prog static_a flags "-std=c++20 --target=x86_64-linux-gnu" prog cpp:{{
  static int counter = 0;
  namespace { int helper() { return counter; } }
  int a() { return helper(); }
}}.
cpp.prog static_b flags "-std=c++20 --target=x86_64-linux-gnu" prog cpp:{{
  static int counter = 0;
  namespace { int helper() { return counter + 1; } }
  int b() { return helper(); }
}}.

Example static_internal :
  li_internal <$> link_of static_a "counter"%cpp_name = Some true.
Proof. vm_compute. reflexivity. Qed.

(** The two [helper()]s also differ, so the program has no single entry for
    them. *)
Example internal_shared :
  link_check [static_a; static_b] =
    [Lsymbol_mismatch "(anonymous namespace)::helper()";
     Linternal_shared "(anonymous namespace)::helper()"; Linternal_shared "counter"].
Proof. vm_compute. reflexivity. Qed.

Example internal_alone : link_check [static_a] = [].
Proof. vm_compute. reflexivity. Qed.

(** Weak symbols. A weak declaration that no unit defines is at address 0.
    A strong definition in another unit replaces a weak definition. *)
cpp.prog weak_decl flags "-std=c++20 --target=x86_64-linux-gnu" prog cpp:{{
  extern int hook() __attribute__((weak));
  int call() { return 0; }
}}.

Example undefined_weak : link_check [weak_decl] = [Lundefined_weak "hook()"].
Proof. vm_compute. reflexivity. Qed.

cpp.prog weak_def flags "-std=c++20 --target=x86_64-linux-gnu" prog cpp:{{
  __attribute__((weak)) int h() { return 1; }
}}.
cpp.prog strong_def flags "-std=c++20 --target=x86_64-linux-gnu" prog cpp:{{
  int h() { return 2; }
}}.

Example weak_replaced : link_check [weak_def; strong_def] = [Lsymbol_mismatch "h()"].
Proof. vm_compute. reflexivity. Qed.

Example weak_alone :
  li_weak <$> link_of weak_def "h()"%cpp_name = Some true /\ link_check [weak_def] = [].
Proof. vm_compute. split; reflexivity. Qed.

(** A declaration says <<noexcept>>, and the definition does not. *)
cpp.prog noexcept_decl flags "-std=c++20 --target=x86_64-linux-gnu" prog cpp:{{
  void k() noexcept;
  void call_k() { k(); }
}}.
cpp.prog throwing_def flags "-std=c++20 --target=x86_64-linux-gnu" prog cpp:{{
  void k() { }
}}.

Example exception_mismatch :
  link_check [noexcept_decl; throwing_def] = [Lexception_mismatch "k()"].
Proof. vm_compute. reflexivity. Qed.

(** An <<extern "C">> variable declared in a namespace is the global
    variable of that name ([dcl.link]/7). *)
cpp.prog extern_c_ns flags "-std=c++20 --target=x86_64-linux-gnu" prog cpp:{{
  namespace ns { extern "C" int shared; }
  int read_shared() { return ns::shared; }
}}.
cpp.prog extern_c_global flags "-std=c++20 --target=x86_64-linux-gnu" prog cpp:{{
  extern "C" int shared;
  int shared = 0;
}}.

Example extern_c_namespace :
  link_check [extern_c_ns; extern_c_global] = [].
Proof. vm_compute. reflexivity. Qed.

(** In one unit, a structured name with two different link names denotes two
    entities, so the parser drops the symbol ([dropped_symbols]). These decls
    stand for cpp2v output that gives two entities one structured name. *)
Definition clash_unit : translation_unit :=
  (skylabs.lang.cpp.parser.translation_unit.list_decls
     [Dvariable "x"%cpp_name Tint global_init.NoInit;
      Dlink "x"%cpp_name "x_one" false false false None;
      Dlink "x"%cpp_name "x_two" false false false None] abi.abi_default).1.

Example clash_dropped :
  clash_unit.(symbols) !! "x"%cpp_name = None /\
  clash_unit.(dropped_symbols) = ["x"%cpp_name].
Proof. vm_compute. split; reflexivity. Qed.

(** The compiler gives the base-object constructor of [A] the link name
    <<_ZN1AC2Ev>>, and the units do not record it. Unit [base_ctor_b]
    replaces it with an <<extern "C">> function of that name. *)
cpp.prog base_ctor_a flags "-std=c++20 --target=x86_64-linux-gnu" prog cpp:{{
  struct A { int x; A() : x(1) {} };
  struct B : A { B() {} };
  int test() { B b; return b.x; }
}}.
cpp.prog base_ctor_b flags "-std=c++20 --target=x86_64-linux-gnu" prog cpp:{{
  extern "C" void _ZN1AC2Ev(void*) { }
}}.

Example base_ctor_mangled :
  li_mangled <$> link_of base_ctor_a "A::A()"%cpp_name = Some true.
Proof. vm_compute. reflexivity. Qed.

Example base_ctor_replaced :
  link_check [base_ctor_a; base_ctor_b] = [Lreserved_link_name "_ZN1AC2Ev" "_ZN1AC2Ev"].
Proof. vm_compute. reflexivity. Qed.

(** The two overloads of [X<int>::f()] have distinct keys. Unit [dropped_b]
    defines an <<extern "C">> function with the link name of one of them. *)
cpp.prog dropped_a flags "-std=c++20 --target=x86_64-linux-gnu" prog cpp:{{
  template<class T> struct X {
    static int f() requires (sizeof(T) == 4) { return 1; }
    static int f() { return 2; }
  };
  template struct X<int>;
}}.
cpp.prog dropped_b flags "-std=c++20 --target=x86_64-linux-gnu" prog cpp:{{
  extern "C" inline int _ZN1XIiE1fEv() { return 5; }
  int main() { return _ZN1XIiE1fEv(); }
}}.

Example dropped_link_name :
  link_check [dropped_a; dropped_b] =
    [Llink_name_clash "_ZN1XIiE1fEv" "_ZN1XIiE1fEv" "X<int>::f(){_ZN1XIiE1fEv}";
     Lreserved_link_name "_ZN1XIiE1fEv" "_ZN1XIiE1fEv"].
Proof. vm_compute. reflexivity. Qed.

(** In one unit, the asm label of the internal [a] binds [b] to [a]. *)
cpp.prog internal_label flags "-std=c++20 --target=x86_64-linux-gnu" prog cpp:{{
  static int a __asm__("s") = 1;
  extern int b __asm__("s");
  int test() { a = 1; b = 2; return a; }
}}.

Example internal_label_clash :
  link_check [internal_label] = [Lmissing_definition "b"; Llink_name_clash "s" "a" "b"].
Proof. vm_compute. reflexivity. Qed.

(** The clash is found whichever of the two functions has the link name [foo]. *)
cpp.prog dropped_label_first flags "-std=c++20 --target=x86_64-linux-gnu" prog cpp:{{
  template<class T> struct X {
    static int f() __asm__("foo") { return 1; }
    static int f() requires (sizeof(T) == 4) { return 2; }
  };
  template struct X<int>;
}}.
cpp.prog dropped_label_last flags "-std=c++20 --target=x86_64-linux-gnu" prog cpp:{{
  template<class T> struct X {
    static int f() requires (sizeof(T) == 4) { return 2; }
    static int f() __asm__("foo") { return 1; }
  };
  template struct X<int>;
}}.
cpp.prog foo_unit flags "-std=c++20 --target=x86_64-linux-gnu" prog cpp:{{
  extern "C" inline int foo() { return 1; }
  int use_foo() { return foo(); }
}}.

Example dropped_label :
  List.In (Llink_name_clash "foo" "foo" "X<int>::f()") (link_check [dropped_label_first; foo_unit]) /\
  List.In (Llink_name_clash "foo" "foo" "X<int>::f()") (link_check [dropped_label_last; foo_unit]).
Proof. vm_compute. tauto. Qed.

(** The unconstrained function has a key only in [dropped_a]. The two
    names have the same link name, so the linker can choose either body. *)
cpp.prog dropped_other flags "-std=c++20 --target=x86_64-linux-gnu" prog cpp:{{
  template<class T> struct X {
    static int f() { return 3; }
  };
  template struct X<int>;
}}.

Example dropped_shared :
  List.In (Llink_name_clash "_ZN1XIiE1fEv" "X<int>::f()" "X<int>::f(){_ZN1XIiE1fEv}") (link_check [dropped_a; dropped_other]) /\
  link_check [dropped_a; dropped_a] = [].
Proof. vm_compute. tauto. Qed.

(** cpp2v rejects the function [f] of unit [unsupported_def], which replaces
    the weak [f] of the other unit. *)
cpp.prog unsupported_def flags "-std=c++20 --target=x86_64-linux-gnu" prog cpp:{{
  struct S { int x; };
  typedef S US __attribute__((aligned(1)));
  extern "C" int f(US) { return 0; }
}}.
cpp.prog weak_f flags "-std=c++20 --target=x86_64-linux-gnu" prog cpp:{{
  extern "C" __attribute__((weak)) int f() { return 1; }
  int call_f() { return f(); }
}}.

Example unsupported_definition :
  link_check [unsupported_def; weak_f] = [Lunsupported_symbol "f"] /\
  link_check [weak_f; unsupported_def] = [Lunsupported_symbol "f"].
Proof. vm_compute. split; reflexivity. Qed.

(** The prefix <<\01>> of an asm label is not part of the link name. *)
cpp.prog raw_label flags "-std=c++23 --target=x86_64-linux-gnu" prog cpp:{{
  extern "C" int g() __asm__("\01f");
  extern "C" __attribute__((weak)) int g() { return 1; }
}}.

Example raw_label_clash :
  link_check [row66_a; raw_label] = [Llink_name_clash "f" "f" "g"].
Proof. vm_compute. reflexivity. Qed.

(** The assembler reads the label <<f@@V1>> as the default version of [f],
    which replaces the weak [f] of the other unit. *)
cpp.prog version_label flags "-std=c++20 --target=x86_64-linux-gnu" prog cpp:{{
  extern "C" int f2() __asm__("f@@V1");
  extern "C" int f2() { return 0; }
}}.

Example version_label_unsupported :
  link_check [version_label; weak_f] = [Lunsupported_link_name "f2" "f@@V1"].
Proof. vm_compute. reflexivity. Qed.

(** For <<target_clones>>, clang emits the default version of [clone_f] as
    <<clone_f.default.1>>, which replaces the weak [clone_g]. *)
cpp.prog clones_unit flags "-std=c++20 --target=x86_64-linux-gnu" prog cpp:{{
  extern "C" __attribute__((target_clones("avx2","default"))) int clone_f() { return 0; }
}}.
cpp.prog clone_label flags "-std=c++20 --target=x86_64-linux-gnu" prog cpp:{{
  extern "C" int clone_g() __asm__("clone_f.default.1");
  extern "C" __attribute__((weak)) int clone_g() { return 1; }
}}.

(** cpp2v adds the version attribute to the link name of a multiversioned
    function, so the link name of [clone_f] is not a plain symbol name. *)
Definition clone_f_error : link_error :=
  Lunsupported_link_name "clone_f" "clone_f.__attribute__((target_clones(""avx2"", ""default"")))".

Example clone_label_unsupported :
  link_check [clones_unit; clone_label] =
    [clone_f_error; Lunsupported_link_name "clone_g" "clone_f.default.1"].
Proof. vm_compute. reflexivity. Qed.

(** With the version attribute, the link names of [clone_f] and [clone_h] are
    different, although both define the symbol <<clone_f>>. The error for
    [clone_f] rejects this program. *)
cpp.prog clone_base_label flags "-std=c++20 --target=x86_64-linux-gnu" prog cpp:{{
  extern "C" int clone_h() __asm__("clone_f");
  extern "C" __attribute__((weak)) int clone_h() { return 1; }
}}.

Example clone_base_label_unsupported :
  link_check [clones_unit; clone_base_label] = [clone_f_error].
Proof. vm_compute. reflexivity. Qed.

(** clang gives the label of a destructor to its deleting variant too, so
    <<delete p>> does not call [L::operator delete]. The copy constructor of
    [L] is not trivial and the unit does not use it. Without elaboration it
    has no body, so the check also reports it. *)
cpp.prog dtor_label flags "-std=c++20 --target=x86_64-linux-gnu" prog cpp:{{
  struct L {
    virtual ~L() __asm__("ldtor");
    static void operator delete(void* p) { }
  };
  L::~L() { }
  void destroy(L* p) { delete p; }
}}.

Example dtor_label_unsupported :
  link_check [dtor_label] =
    [Lmissing_definition "L::L(const L&)"; Lunsupported_link_name "L::~L()" "ldtor"].
Proof. vm_compute. reflexivity. Qed.

(** The two overloads in [static_overloads] have distinct names. The
    [pass_object_size] overload has a different key in [external_overload]
    because it has external linkage there. *)
cpp.prog static_overloads flags "-std=c++20 --target=x86_64-linux-gnu" prog cpp:{{
  int obj;
  static void f(int *const p) { }
  void call_static() { f(&obj); }
  static void f(int *const p __attribute__((pass_object_size(0)))) { for (;;) { } }
}}.
cpp.prog external_overload flags "-std=c++20 --target=x86_64-linux-gnu" prog cpp:{{
  inline void f(int *const p __attribute__((pass_object_size(0)))) { for (;;) { } }
  void call_external() { int x = 0; f(&x); }
}}.

Example distinct_overloads :
  has_symbol static_overloads "f(int*)" = true /\
  has_symbol static_overloads "f(int*){_ZL1fPiU17pass_object_size0}" = true /\
  has_symbol external_overload "f(int*){_Z1fPiU17pass_object_size0}" = true /\
  link_check [static_overloads; external_overload] = [] /\
  link_check [external_overload; static_overloads] = [].
Proof. vm_compute. repeat split. Qed.

(** The units have different ABIs. *)
cpp.prog arm_unit flags "-std=c++20 --target=aarch64-linux-gnu" prog cpp:{{
  int on_arm() { return 0; }
}}.

Example abi_mismatch : link_check [def_unit; arm_unit] = [Labi_mismatch].
Proof. vm_compute. reflexivity. Qed.

(** Three units: each error about link names is reported once. *)
Example three_units :
  link_check [row67_a; row67_b; row67_a] = link_check [row67_a; row67_b] /\
  link_check [static_a; static_a; static_a] =
    [Linternal_shared "(anonymous namespace)::helper()"; Linternal_shared "counter"].
Proof. vm_compute. split; reflexivity. Qed.

(** A declaration that no unit uses does not stop the lemmas: the units are
    still [link_compatible], and [f(int)] has a definition. *)
cpp.prog unused_decl flags "-std=c++20 --target=x86_64-linux-gnu" prog cpp:{{
  void never_called();
  int f(int);
  int call_f(int a) { return f(a); }
}}.

Example unused_declaration :
  link_check [unused_decl; def_unit] = [Lmissing_definition "never_called()"].
Proof. vm_compute. reflexivity. Qed.

Example compatible_units :
  sub_module unused_decl (link_program [unused_decl; def_unit]) /\
  exists tu o, tu ∈ [unused_decl; def_unit] /\ tu.(symbols) !! "f(int)"%cpp_name = Some o /\
    ObjValue_is_definition o = true.
Proof.
  have Hok : link_compatible [unused_decl; def_unit] = true by vm_compute.
  have Hin : unused_decl ∈ [unused_decl; def_unit] by apply elem_of_cons; left.
  split; first exact: link_check_sub_module Hok _ Hin.
  destruct (unused_decl.(symbols) !! "f(int)"%cpp_name) as [o|] eqn:Ho; last by vm_compute in Ho.
  have Hp : program_defines [unused_decl; def_unit] "f(int)" = true by vm_compute.
  have [tu [o' [? [? [? _]]]]] := link_check_definition _ Hok _ _ _ Hin Ho Hp.
  by exists tu, o'.
Qed.

(** The friend redeclares an explicit instantiation. The call in [foo] uses
    the definition of this unit, which has internal linkage. *)
cpp.prog friend_a flags "-std=c++20" prog cpp:{{
  namespace {
    template<int a, int b> struct T;
    template<int a> int func(T<a, 3> *t) { return 1; }
    template int func<2>(T<2, 3> *);
    template<int a, int b> struct T {
      friend int func<a>(T<a, 3> *t);
      int foo();
    };
    template<int a, int b> int T<a, b>::foo() { return func((T<2, 3> *)0); }
  }
  int fa() { T<2, 3> t; return t.foo(); }
}}.

cpp.prog friend_b flags "-std=c++20" prog cpp:{{
  namespace {
    template<int a, int b> struct T;
    template<int a> int func(T<a, 3> *t) { return 2; }
  }
  int fb() { return func<2>(nullptr); }
}}.

Example friend_definition :
  let n := "template <int> (anonymous namespace)::func<2>((anonymous namespace)::T<`0, 3>*) -> int"%cpp_name in
  (match friend_a.(symbols) !! n with
   | Some (Ofunction f) => f.(f_body)
   | _ => None
   end) = Some (Impl (Sseq [Sreturn (Some (Eint 1 Tint))])) /\
  (li_internal <$> link_of friend_a n) = Some true /\
  link_check [friend_a; friend_b] =
    [Lsymbol_mismatch n; Linternal_shared n; Linternal_shared "(anonymous namespace)::T<2, 3>"].
Proof. vm_compute. repeat split. Qed.
