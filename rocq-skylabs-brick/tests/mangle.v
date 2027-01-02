(*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)
Require Import stdpp.fin_maps.
Require Import skylabs.lang.cpp.parser.
Require Import skylabs.lang.cpp.parser.plugin.cpp2v.
Require Import skylabs.lang.cpp.semantics.link_check.
Require Import skylabs.lang.cpp.syntax.mangle.
Require Import skylabs.lang.cpp.syntax.name_notation.

(** * The mangler against Clang's link names *)

(** ** Ordinary names and unnamed namespaces *)

cpp.prog good flags "-std=c++20 --target=x86_64-linux-gnu" prog cpp:{{
  namespace a { namespace b {
    struct S { int x; };
    enum class E : int { e };
    template <class T, class U = T> struct P { T t; U u; void set(T, U const&); };
    template <int n, bool b, char c, E e> struct V { static int v; };
    void f(S, S*, S const*, S&, S&&, S volatile&, S const volatile*);
    void back(P<S>, P<S, P<S>>, P<S>*, S, P<S>);
  } }
  using namespace a::b;

  // builtin types
  void t1(bool, char, signed char, unsigned char, short, unsigned short, int, unsigned);
  void t2(long, unsigned long, long long, unsigned long long, __int128, unsigned __int128);
  void t3(wchar_t, char8_t, char16_t, char32_t, float, double, decltype(nullptr));

  // compound types and back references
  void c1(int*, int*, int**, int const*, int const* const*, int const*);
  void c2(int (*)(int), void (*)(), int (*)(char const*, ...), void (&)(int*, int*));
  void c3(int (&)[3], int const (&)[3], int (*)[2][4], int (&)[]);
  void c4(int S::*, int (S::*)(S), int (S::*)(S));
  void c5(a::b::S, a::b::E, a::b::E const&);
  void many(struct A0*, struct A1*, struct A2*, struct A3*, struct A4*, struct A5*, struct A6*,
            struct A7*, struct A8*, struct A9*, struct B0*, struct B1*, struct B2*, struct B3*,
            struct B4*, struct B5*, struct B6*, struct B7*, struct B8*, struct B9*, B8*, B9*);
  void args(V<1, true, 'a', E::e>, V<-1, false, 'b', E::e>);

  // members and operators
  struct C {
    C(); C(int); C(C const&); ~C();
    void n(); void c() const; void v() volatile; void cv() const volatile;
    void l() &; void r() &&; void cl() const&;
    C operator+(C) const; C operator-() const; C& operator*(); C* operator&(); C operator-(int);
    C& operator++(); C operator++(int); C& operator+=(C const&); C& operator=(C const&);
    bool operator==(C const&) const; bool operator<(C) const; int operator()(int, int);
    int& operator[](int); C* operator->(); int operator,(int); bool operator!();
    explicit operator bool() const; operator int const*();
    static int s; static void sf(C);
    struct I { void f(I, C); };
    static void* operator new(unsigned long); static void operator delete(void*);
  };
  C operator/(C, C); C operator<<(C, int); bool operator&&(C, C);
  C operator""_c(unsigned long long);

  namespace std {
    struct any { any(); void f(any); };
    void g(any, any*);
    template <class T> struct allocator {};
    template <class T> struct char_traits {};
    template <class C, class T = char_traits<C>, class A = allocator<C>> struct basic_string {
      void size() const;
    };
    void h(allocator<int>, basic_string<char>, basic_string<wchar_t>, char_traits<char>);
  }
  void use(std::any, std::allocator<int>, std::basic_string<char>, std::basic_string<char>*);
  template struct std::basic_string<char>;
  template <class T> int var = 0;
  template int var<S>;

  // local names, internal linkage and the unnamed namespace
  inline int counter(int) {
    static int count;
    struct L { int get() { return 1; } };
    return L().get() + count++;
  }
  int k() { return counter(1); }
  static int si; static int sf(int) { return si; }
  namespace a { static int nsi() { return sf(1); } int x() { return nsi(); } }
  namespace { int ui; int uf() { return ui; } }
  int m() { return uf(); }
  int main() { static int ms; return ms; }
}}.

#[local] Open Scope pstring_scope.
Example good_all : report good = Report 78 [] [].
Proof. vm_compute. reflexivity. Qed.

cpp.prog minus flags "-std=c++20 --target=x86_64-linux-gnu" prog cpp:{{
  namespace ops {
    struct X { X operator-(); X operator-(X const&); };
    X operator-(X const&);
  }
  ops::X operator-(ops::X const&);
}}.

Example minus_links :
  minus.(dropped_symbols) = [] /\ counts (report minus) = (3, 2, 0)%nat.
Proof. vm_compute. split; reflexivity. Qed.

cpp.prog templates flags "-std=c++20 --target=x86_64-linux-gnu" prog cpp:{{
  template<class T> void swap(T& a, T& b) {}
  template<class T, class U> auto add(T a, U b) -> decltype(a + b) { return a + b; }
  template<class T> auto id(T a) -> decltype(a) { return a; }
  template<class T, T v> void value() {}
  template<class T> typename T::type nested(T) { return {}; }
  template<class T> auto call() -> decltype(T::foo()) { return T::foo(); }
  template<class T> void bytes(char (&a)[sizeof(T)]) {}
  template<class T> auto cast(T t) -> decltype(static_cast<long>(t)) { return t; }
  template<class T> struct X {
    template<class U> operator U*() const { return nullptr; }
    template<class U> T f(U, T) & { return {}; }
    template<class U> X(T, U) {}
  };
  template<template<class> class F, class T, int N> void arr(F<T>&, T (&)[N]) {}
  template<class... Ts> void pack(Ts... xs) {}
  template<int... Is> void ints() {}
  template<template<class> class... Fs> void types() {}
  template<class T> void var(T, ...) {}
  void dots(...);

  struct S { using type = int; static int foo(); int x; void f(int); };
  int v; void f(int);
  enum E { e = 2 };
  template<auto V> int g() { return 0; }
  template<const int& r, const int* p, const int S::*m> void qualified() {}
  template<int* p, int &r, void (*f)(int), int S::*m, void(S::*mf)(int)> void ptr() {}
  void use() {
    X<int> x(1, 'a'); double* p = x; x.f(1L, 2);
    int a[2]; arr(x, a); swap(a[0], a[1]); add(1, 2L); id(3);
    char b[sizeof(int)]; bytes<int>(b); nested(S{}); call<S>(); cast(3);
    value<char, 'x'>(); pack(); pack(1, 2L); ints<>(); ints<1, 2>(); types<>(); types<X>(); var(1, 2);
    g<3>(); g<'c'>(); g<e>(); g<&v>(); g<&f>(); g<&S::f>(); g<&S::x>(); g<nullptr>();
    qualified<v, &v, &S::x>();
    ptr<&v, v, f, &S::x, &S::f>(); ptr<nullptr, v, nullptr, nullptr, nullptr>();
  }
}}.

Example templates_all : counts (report templates) = (34, 5, 0)%nat.
Proof. vm_compute. reflexivity. Qed.

(** ** Names with extra ABI data or missing information *)

cpp.prog gaps flags "-std=c++20 --target=x86_64-linux-gnu" prog cpp:{{
  template <class T> T id(T x) { return x; }
  int inst() { return id(1); }

  void variadic(char const*, ...);
  void noexcept_type(void (*)() noexcept);
  void nested_restrict(int* __restrict*);
  struct Q; void member_qualifiers(int (Q::*)() const);
  __attribute__((abi_tag("t"))) int abi_tag();
  template <class T> struct R { void constrained() requires (sizeof(T) == 4); };
  void use(R<int> r) { r.constrained(); }

  struct Base { Base(int); };
  struct Inherits : Base { using Base::Base; };
  Inherits inherits(1);

  struct Unnamed { struct { int x; void f() {} } u; };
  void unnamed(Unnamed& u) { u.u.f(); }
  inline auto lambda() { return [](int x) { return x; }; }
  int call() { return lambda()(1); }

  // The name does not say if ns is a namespace or a class.
  namespace ns { struct T {}; void operator-(T); }

  // The linkage of the function that contains a name
  static int internal() { static int x; return x; }
  int use_internal() { return internal(); }
}}.

Example gaps_all : report gaps = Report 24
  [("_ZZ6lambdavENKUliE_cvPFiiEEv", ["unnamed type: index"]);
   ("_ZZ6lambdavENUliE_8__invokeEi", ["unnamed type: index"]);
   ("_ZN2nsngENS_1TE", ["operator: class or namespace scope"]);
   ("_ZN8InheritsCI14BaseEi", ["inherited constructor"]);
   ("_ZN7UnnamedUt_1fEv", ["unnamed type: first declaration"]);
   ("_ZN7UnnamedUt_C1Ev", ["unnamed type: first declaration"]);
   ("_ZN7UnnamedUt_D1Ev", ["unnamed type: first declaration"]);
   ("_ZZ6lambdavENKUliE_clEi", ["unnamed type: index"]);
   ("_ZZ6lambdavENUliE_D1Ev", ["unnamed type: index"]);
   ("_ZZ6lambdavENUliE_C1Ev", ["unnamed type: index"]);
   ("_ZZ6lambdavENUliE_C1ERKS_", ["unnamed type: index"]);
   ("_ZZ6lambdavENUliE_aSERKS_", ["unnamed type: index"]);
   ("_ZZ6lambdavENUliE_C1EOS_", ["unnamed type: index"]);
   ("_ZZ6lambdavENUliE_aSEOS_", ["unnamed type: index"])]
  [].
Proof. vm_compute. reflexivity. Qed.

Definition link : link_info := Build_link_info "_Z1fPDoFvvE" true false false None.

Example keyed : check_name link "f(void (*)()){_Z1fPDoFvvE}"%cpp_name = Verified.
Proof. vm_compute. reflexivity. Qed.

Example wrong_key :
  check_name link "f(void (*)()){_Z1fPFvvE}"%cpp_name = Wrong "_Z1fPFvvE".
Proof. vm_compute. reflexivity. Qed.

Example nested_key :
  check_name link "Tag<void (*)()>{3TagIPDoFvvEE}::m(int)"%cpp_name =
    Unverified ["nested keyed name"].
Proof. vm_compute. reflexivity. Qed.

Example abi_tags :
  check_name (Build_link_info "_Z1fB10abcdefghijB1xv" true false false None)
    "f()"%cpp_name = Verified.
Proof. vm_compute. reflexivity. Qed.

Example short_tag :
  check_name (Build_link_info "_Z1fB3xv" true false false None)
    "f()"%cpp_name = Wrong "_Z1fv".
Proof. vm_compute. reflexivity. Qed.

Example internal_without_L :
  check_name (Build_link_info "_Z1fv" true true false None)
    "f()"%cpp_name = Verified.
Proof. vm_compute. reflexivity. Qed.

Example inherited_base :
  check_name (Build_link_info "_ZN1DCI21BEi" true false false None)
    "D::D(int)"%cpp_name = Unverified ["inherited constructor"].
Proof. vm_compute. reflexivity. Qed.

(** A mismatch is diagnostic. Only a collision drops the symbol. *)
Example wrong_kept :
  let tu := (translation_unit.list_decls
    [Dvariable "x"%cpp_name Tint global_init.Extern;
     Dlink "x"%cpp_name "_Z1y" true false false None;
     Dvariable "y"%cpp_name Tint global_init.Extern;
     Dlink "y"%cpp_name "_Z1y" true false false None;
     Dlink "y"%cpp_name "_Z1y.collision" true false false None;
     Dvariable "z"%cpp_name Tint global_init.Extern;
     Dlink "z"%cpp_name "label" false false false None] abi.abi_default).1 in
  (report tu).(wrong) = [("_Z1y", "_Z1x"); ("_Z1y.collision", "_Z1y")] /\
  tu.(dropped_symbols) = ["y"%cpp_name] /\ tu.(symbols) !! "y"%cpp_name = None /\
  tu.(symbols) !! "x"%cpp_name = Some (Ovar Tint global_init.Extern) /\
  tu.(symbols) !! "z"%cpp_name = Some (Ovar Tint global_init.Extern).
Proof. vm_compute. repeat split. Qed.

cpp.prog signatures flags "-std=c++23 --target=x86_64-linux-gnu" prog cpp:{{
  struct A { operator auto() const { return 1; } void f(this A&); };
  struct B { operator decltype(auto)() const { return 2; } };
  void object_size(int *const p __attribute__((pass_object_size(0))));
  void __regcall g();
  template<class T> struct F {
    friend void h(F) requires (sizeof(T) > 0) {}
  };
  void use() { h(F<int>{}); }
  inline int x = []{ return 1; }() + []{ return 2; }();
  extern "C" { int y = []{ return 3; }(); }
}}.

Example signatures_match :
  (report signatures).(wrong) = [] /\ signatures.(dropped_symbols) = [].
Proof. vm_compute. split; reflexivity. Qed.

Example variable_lambdas :
  is_Some (signatures.(types) !! "x::@0"%cpp_name) /\
  is_Some (signatures.(types) !! "x::@1"%cpp_name) /\
  is_Some (signatures.(types) !! "y::@0"%cpp_name).
Proof. vm_compute. repeat split; eexists; reflexivity. Qed.

(** C linkage has a source name without parameter types in a local name. *)
cpp.prog c_locals flags "-std=c++20 --target=x86_64-linux-gnu" prog cpp:{{
  template<class T> int app(T t) { return t.m(); }
  extern "C" int cg(int x) {
    struct L { int v; int m() { return v; } };
    static int s;
    return app(L{x}) + s;
  }
}}.

Example c_local_links :
  c_locals.(dropped_symbols) = [] /\
  (report c_locals).(wrong) = [] /\
  (report c_locals).(unverified) = [] /\
  is_Some (c_locals.(symbols) !! "template <class> app<extern ""C"" cg::L>($0) -> int"%cpp_name) /\
  is_Some (c_locals.(symbols) !! "extern ""C"" cg::s"%cpp_name).
Proof. vm_compute. repeat split; eexists; reflexivity. Qed.

Example c_local_wrong :
  compare_symbol "_ZN2cg1sE" "_ZZ2cgE1s" = Wrong "_ZN2cg1sE".
Proof. vm_compute. reflexivity. Qed.

(** Function parameters in dependent types. *)
cpp.prog dependent flags "-std=c++20 --target=x86_64-linux-gnu" prog cpp:{{
  struct X { int x; int foo() const; };
  template<class T> int p1(T t, decltype(t.foo()) * = nullptr) { return 1; }
  template<class T> int p2(const T &t, decltype(t.x) u = 0) { return 1; }
  template<class T> void h(T t, int (*f)(decltype(t + 1))) {}
  template<class T> void m(T t, void (*f)(T x, decltype(t + x))) {}
  template<class T> auto a1(const T t) -> decltype(t + 1) { return t; }
  namespace n { template<class T> int adl(T) { return 1; } }
  template<class T> auto c6(T t) -> decltype(::n::adl<T>(t)) { return 1; }
  template<class T> struct S { static T c; };
  template<class U> auto b4(U u) -> decltype(S<U>::c) { return u; }
  template<class T> struct G { static T c; };
  template<class U> auto b5(U u) -> decltype(::G<U>::c) { return u; }
  void use(X x) {
    p1(x); p2(x); h<int>(1, nullptr); m<int>(1, nullptr);
    a1(1); c6(1); b4(1); b5(1);
  }
}}.

Definition keyed_links (tu : translation_unit) : list (name * link_info) :=
  List.filter (fun p => if p.1 is Nkeyed _ _ then true else false) tu.(symbol_links).

Example dependent_links :
  let r := report dependent in
  dependent.(dropped_symbols) = [] /\ r.(wrong) = [] /\
  map fst r.(unverified) = ["_Z2b4IiEDtsr1SIT_EE1cES0_"] /\
  map (fun p => p.2.(li_symbol)) (keyed_links dependent) =
    ["_Z2b5IiEDtgssr1GIT_EE1cES0_"; "_Z2c6IiEDTclgssr1nE3adlIT_Efp_EES0_";
     "_Z2a1IiEDTplfpK_Li1EET_"; "_Z1mIiEvT_PFvS0_DTplfL1p_fL0p_EE";
     "_Z1hIiEvT_PFiDTplfL1p_Li1EEE"; "_Z2p2I1XEiRKT_DtdtfL0p_1xE";
     "_Z2p1I1XEiT_PDTcldtfL0p_3fooEE"].
Proof. vm_compute. repeat split. Qed.

(** Conversions of declaration arguments and expressions in signatures. *)
cpp.prog arguments flags "-std=c++20 --target=x86_64-linux-gnu" prog cpp:{{
  extern const char hello[] = "hello";
  template<const char *S> struct Str { static char get() { return *S; } };
  template<const char *S> int len() { return *S; }
  constexpr int primes[] = {2, 3, 5};
  template<const int *P, int N> struct Table { int get() { return P[N-1]; } };
  struct C { int i; int f(int); };
  int i;
  C c;
  template<const int *P> struct Ptr { int get() { return *P; } };
  template<const C &R> struct Ref { int get() { return R.i; } };
  template<const int C::*M> struct Mem { int get() { return c.*M; } };

  int f(int);
  using F = int(*)(int);
  F make();
  template<class T> T&& forward(T&);
  template<class T, class A> auto invoke(T t, A a) -> decltype(forward<T>(t)(a));
  template<class T, class A> auto deref(T t, A a) -> decltype((*t)(a));
  template<class T> auto twice(T t) -> decltype(t()(1));
  template<class T, class M> auto call(T &t, M m) -> decltype((t.*m)(1));
  template<class T, class R> auto member(T *t, R T::*m) -> decltype(t->*m);
  template<class T> auto del(T *p) -> decltype(delete p);
  template<class T, class U> auto diff(T *p, U *q) -> decltype(p - q);
  template<class R, class A> auto apply(R (*p)(A), A a) -> decltype(p(a));
  template<class T, T (*P)(T)> struct A {};
  template<class T> void arg(A<T, f>&);
  C operator*(C, C);
  template<class T> auto mul(T t) -> decltype(operator*(t, t));
  template<class T> auto result(T t) -> decltype(t + 1) (*)(int);
  template<class T> auto init() -> decltype(unsigned{2} + T(3));
  template<class T> void align(decltype(__alignof__(T)));
  struct D { int i; template<class T> auto size(T t) -> decltype(t + sizeof(i)); };

  void use(A<int, f>& a, D d) {
    Str<hello>::get(); len<hello>(); Table<primes, 3>().get();
    Ptr<&i>().get(); Ref<c>().get(); Mem<&C::i>().get();
    invoke(f, 1); deref(f, 1); twice(make); call(c, &C::f); member(&c, &C::i);
    del<int>(nullptr); diff(&i, &i); apply(f, 1); arg(a); mul(c);
    result(1); init<int>(); align<int>(1); d.size(1);
  }
}}.

Example arguments_kept :
  arguments.(dropped_symbols) = [] /\ counts (report arguments) = (28, 26, 0)%nat.
Proof. vm_compute. split; reflexivity. Qed.

(** The spelling of a type or a parameter can affect its mangling. *)
cpp.prog heads flags "-std=c++20 --target=x86_64-linux-gnu" prog cpp:{{
  template<class...> using void_t = void;
  struct X { using x = int; };
  template<class T, void_t<typename T::x> * = nullptr> int a(T);
  template<class T> struct Al {};
  template<class T, class A = Al<T>> struct Vec {};
  template<template<class> class C> int b();
  struct Cfg {};
  extern const Cfg cfg;
  template<class T, const Cfg &C> struct Gd {};
  template<class T> int c(Gd<T, cfg> &);
  template<decltype(auto) V> int d();
  template<class... T> struct S { template<T... V> static int e(); };
  template<bool> struct Bc {};
  template<class T> auto f(T) -> Bc<noexcept(sizeof(T))>;
  template<class T> __typeof__(T() + 1) g(T);
  int h(int i) __attribute__((enable_if(i > 0, "")));
  void use(Gd<int, cfg> &x) {
    a(X{}); b<Vec>(); c(x); d<1>(); S<int, char>::e<1, 'a'>(); f(1); g(1); h(1);
  }
}}.

Example heads_kept :
  heads.(dropped_symbols) = [] /\ (report heads).(wrong) = [] /\
  List.length (keyed_links heads) = 6%nat /\
  List.firstn 2 (map snd (report heads).(unverified)) =
    [["template argument: missing template head"]; ["declaration argument: missing parameter type"]].
Proof. vm_compute. repeat split. Qed.

(** The conditions of both optional swap overloads keep their structure. *)
cpp.prog conditions flags "-std=c++20 --target=x86_64-linux-gnu" prog cpp:{{
  template<class T> constexpr bool movable = true;
  template<class T> constexpr bool swappable = sizeof(T) == 1;
  template<bool b> struct enable_if {};
  template<> struct enable_if<true> { using type = void; };
  template<bool b> using enable_if_t = typename enable_if<b>::type;
  template<class T> enable_if_t<movable<T> && swappable<T>> swap(T&);
  template<class T> enable_if_t<!(movable<T> && swappable<T>)> swap(T&);
  void use(char& x, int& y) { swap(x); swap(y); }
}}.

Example conditions_unkeyed :
  conditions.(dropped_symbols) = [] /\ (report conditions).(wrong) = [] /\
  keyed_links conditions = [] /\ List.length (report conditions).(unverified) = 2%nat.
Proof. vm_compute. repeat split. Qed.

(** Lookup, the pack being counted and the form of initialization matter. *)
cpp.prog first flags "-std=c++20 --target=x86_64-linux-gnu" prog cpp:{{
  int f(int); int f(long);
  template<int> struct Z {};
  template<class T, class... A> T mk(A...);
  template<class T> auto g(T t) -> decltype(f(t));
  template<class... T, class... U> auto h(U... u) -> Z<sizeof...(u)> *;
  template<class T> auto k(T) -> decltype(mk<T>(long(1)));
  void use() { g(1); h(1, 2); k(1); }
}}.

cpp.prog second flags "-std=c++20 --target=x86_64-linux-gnu" prog cpp:{{
  int f(int); int f(long);
  template<int> struct Z {};
  template<class T, class... A> T mk(A...);
  template<class T> auto g(T t) -> decltype((f)(t));
  template<class... T, class... U> auto h(U... u) -> Z<sizeof...(T)> *;
  template<class T> auto k(T) -> decltype(mk<T>(long{1}));
  void use() { g(1); h(1, 2); k(1); }
}}.

cpp.prog renamed flags "-std=c++20 --target=x86_64-linux-gnu" prog cpp:{{
  template<int> struct Z {};
  template<class... T, class... U> auto h(U... v) -> Z<sizeof...(v)> *;
  void use() { h(1, 2); }
}}.

Example distinct_expressions :
  renamed.(dropped_symbols) = [] /\ (report renamed).(wrong) = [] /\
  List.length (keyed_links renamed) = 1%nat /\
  List.forallb (fun p => bool_decide (first.(symbols) !! p.1 ≠ None)) (keyed_links renamed) = true /\
  first.(dropped_symbols) = [] /\ second.(dropped_symbols) = [] /\
  (report first).(wrong) = [] /\ (report second).(wrong) = [] /\
  List.length (keyed_links first) = 3%nat /\ List.length (keyed_links second) = 3%nat /\
  List.forallb (fun p => bool_decide (second.(symbols) !! p.1 = None)) (keyed_links first) = true.
Proof. vm_compute. repeat split. Qed.

(** A visible overload can turn a dependent operator into an unresolved call. *)
cpp.prog early flags "-std=c++20 --target=x86_64-linux-gnu" prog cpp:{{
  enum E {};
  struct S { enum { value = 1 }; };
  template<class T> constexpr bool flag = true;
  inline int operator+(E, int) { return 0; }
  inline int operator-(E, int) { return 0; }
  inline int operator+(E) { return 0; }
  inline int operator-(E) { return 0; }
  inline bool operator&&(E, E) { return true; }
  inline bool operator!(E) { return true; }
  template<class T> auto add(T x) -> decltype(x + 1);
  template<class T> auto sub(T x) -> decltype(x - 1);
  template<class T> auto plus(T x) -> decltype(+x);
  template<class T> auto minus(T x) -> decltype(-x);
  template<class T> auto both(T) -> decltype(T::value && T::value);
  template<class T> auto neg(T) -> decltype(!T::value);
  template<class T> auto cond(T) -> decltype(!flag<T> ? +T::value : -T::value + 1);
  template<> inline int add(int) { return 0; }
  template<> inline int sub(int) { return 0; }
  template<> inline int plus(int) { return 0; }
  template<> inline int minus(int) { return 0; }
  template<> inline bool both(S) { return true; }
  template<> inline bool neg(S) { return false; }
  template<> inline int cond(S) { return 1; }
}}.

cpp.prog late flags "-std=c++20 --target=x86_64-linux-gnu" prog cpp:{{
  enum E {};
  struct S { enum { value = 1 }; };
  template<class T> constexpr bool flag = true;
  template<class T> auto add(T x) -> decltype(x + 1);
  template<class T> auto sub(T x) -> decltype(x - 1);
  template<class T> auto plus(T x) -> decltype(+x);
  template<class T> auto minus(T x) -> decltype(-x);
  template<class T> auto both(T) -> decltype(T::value && T::value);
  template<class T> auto neg(T) -> decltype(!T::value);
  template<class T> auto cond(T) -> decltype(!flag<T> ? +T::value : -T::value + 1);
  template<> inline int add(int) { return 0; }
  template<> inline int sub(int) { return 0; }
  template<> inline int plus(int) { return 0; }
  template<> inline int minus(int) { return 0; }
  template<> inline bool both(S) { return true; }
  template<> inline bool neg(S) { return false; }
  template<> inline int cond(S) { return 1; }
  inline int operator+(E, int) { return 0; }
  inline int operator-(E, int) { return 0; }
  inline int operator+(E) { return 0; }
  inline int operator-(E) { return 0; }
  inline bool operator&&(E, E) { return true; }
  inline bool operator!(E) { return true; }
}}.

Example visible_operators :
  early.(dropped_symbols) = [] /\ late.(dropped_symbols) = [] /\
  (report early).(wrong) = [] /\ (report late).(wrong) = [] /\
  List.length (keyed_links early) = 4%nat /\
  List.length (List.filter (fun p => if p.1 is Ninst (core.Nfunction _ _) _ then true else false)
                 early.(symbol_links)) = 3%nat /\
  map fst (map_to_list early.(symbols)) = map fst (map_to_list late.(symbols)) /\
  link_check [early; late] = [].
Proof. vm_compute. repeat split. Qed.

cpp.prog indexed flags "-std=c++20 --target=x86_64-linux-gnu" prog cpp:{{
  enum {} *e;
  namespace N { enum {} *p; }
  namespace N { enum {} *q; }
  namespace N {
    template<class F = decltype([] {})> int answer() {
      void (*f)() = F{};
      f();
      return 42;
    }
  }
  int use() { return N::answer(); }
}}.

(** A unit-specific index does not imply internal linkage. *)
Example indexed_names :
  indexed.(dropped_symbols) = [] /\ (report indexed).(wrong) = [] /\
  link_check [indexed] = [] /\
  List.forallb (fun n => bool_decide (is_Some (indexed.(types) !! n)))
    ["[]@0"; "N::[]@0"; "N::[]@1"; "N::[]@3"]%cpp_name = true /\
  has_symbol indexed "template <class> N::answer<N::[]@3>() -> int" = true.
Proof. vm_compute. repeat split. Qed.
