(*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)
Require Import skylabs.lang.cpp.parser.
Require Import skylabs.lang.cpp.parser.plugin.cpp2v.
Require Import skylabs.lang.cpp.syntax.mangle.

(** * The mangler against Clang's link names *)

(** The link names in [tu] that [mangle_link] does not give, each with the wrong
    result, or with the parts that the name does not determine *)
Definition mismatches (tu : translation_unit)
    : list (PrimString.string * (PrimString.string + list PrimString.string)) :=
  omap (fun '(n, li) =>
    if li.(li_mangled) then
      let '(s, errs) := mangle_why li.(li_internal) n in
      match errs with
      | [] => if bool_decide (s = li.(li_symbol)) then None else Some (li.(li_symbol), inl s)
      | _ => Some (li.(li_symbol), inr errs)
      end
    else None) (rev tu.(symbol_links)).

(** ** Names that determine their link name *)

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

Example good_all : mismatches good = [].
Proof. vm_compute. reflexivity. Qed.

(** The check above is not vacuous. *)
Example good_count :
  Datatypes.length (List.filter (fun p => p.2.(li_mangled)) good.(symbol_links)) = 73%nat.
Proof. vm_compute. reflexivity. Qed.

(** ** Names that do not determine their link name

    Each case needs name syntax that BRiCk does not have. *)

cpp.prog gaps flags "-std=c++20 --target=x86_64-linux-gnu" prog cpp:{{
  // The name of an instance has the parameter types of the instance. The ABI
  // mangles the signature of the template, with its return type.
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

  // The name does not say if [ns] is a namespace or a class, so this unary
  // operator is taken for a binary member.
  namespace ns { struct T {}; void operator-(T); }

  // The linkage of the function that contains a name
  static int internal() { static int x; return x; }
  int use_internal() { return internal(); }
}}.

#[local] Open Scope pstring_scope.
Example gaps_all : mismatches gaps =
  [("_Z8variadicPKcz", inl "_Z8variadicPKc");
   ("_Z13noexcept_typePDoFvvE", inl "_Z13noexcept_typePFvvE");
   ("_Z15nested_restrictPrPi", inl "_Z15nested_restrictPPi");
   ("_Z17member_qualifiersM1QKFivE", inl "_Z17member_qualifiersM1QFivE");
   ("_Z7abi_tagB1tv", inl "_Z7abi_tagv");
   ("_ZN1RIiE11constrainedEvQeqstT_Li4E", inl "_ZN1RIiE11constrainedEv");
   ("_ZZ6lambdavENKUliE_cvPFiiEEv", inr ["unnamed type: index"]);
   ("_ZZ6lambdavENUliE_8__invokeEi", inr ["unnamed type: index"]);
   ("_ZN2nsngENS_1TE", inl "_ZN2nsmiENS_1TE");
   ("_Z2idIiET_S0_", inr ["function template instance"]);
   ("_ZN8InheritsCI14BaseEi", inl "_ZN8InheritsC1Ei");
   ("_ZN7UnnamedUt_1fEv", inr ["unnamed type: first declaration"]);
   ("_ZZ6lambdavENKUliE_clEi", inr ["unnamed type: index"]);
   ("_ZZ6lambdavENUliE_D1Ev", inr ["unnamed type: index"]);
   ("_ZZL8internalvE1x", inl "_ZZ8internalvE1x")].
Proof. vm_compute. reflexivity. Qed.
