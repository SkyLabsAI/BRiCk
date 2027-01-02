(*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)

(** For a struct's defaulted copy or move constructor with a [Defaulted]
    body, [wp_ctor] runs the initializer list [defaulted_copy.inits] (see
    <<syntax/translation_unit.v>>). cpp2v defines every defaulted special
    member that it can, in every mode, and prints clang's initializer list.
    The tests below compute [defaulted_copy.inits] for these constructors and
    check that it is equal to clang's list, and that it is [None] in the cases
    it does not support. *)

Require Import skylabs.lang.cpp.parser.
Require Import skylabs.lang.cpp.parser.plugin.cpp2v.

(** The initializer list that [wp_ctor] runs for the defaulted constructor
    [n], if its body is [Defaulted]. The list does not depend on the body. *)
Definition synth (tu : translation_unit) (n : name) : option (list Initializer) :=
  match tu.(symbols) !! n with
  | Some (Oconstructor c) =>
    match c.(c_body), tu.(types) !! c.(c_class) with
    | Some (Defaulted | CompilerProvided _), Some (Gstruct s) =>
      defaulted_copy.inits tu c.(c_class) s c.(c_params)
    | _, _ => None
    end
  | _ => None
  end.

(** The initializer list of constructor [n], defined by clang. *)
Definition elaborated (tu : translation_unit) (n : name) : option (list Initializer) :=
  match tu.(symbols) !! n with
  | Some (Oconstructor c) =>
    match c.(c_body) with
    | Some (CompilerProvided (inits, Sseq [])) => Some inits
    | _ => None
    end
  | _ => None
  end.

(** Defaulted in [tu] ([Defaulted] or clang's body), with clang's body in
    [tu']. *)
Definition defaulted_and_defined (tu tu' : translation_unit) (n : name) : bool :=
  match tu.(symbols) !! n, elaborated tu' n with
  | Some (Oconstructor c), Some _ =>
    match c.(c_body) with Some (Defaulted | CompilerProvided _) => true | _ => false end
  | _, _ => false
  end.

(** Agreement: the synthesized list exists and is equal to clang's. *)
Definition agree (tu tu' : translation_unit) (n : name) : bool :=
  defaulted_and_defined tu tu' n &&
  bool_decide (is_Some (synth tu n)) &&
  bool_decide (synth tu n = elaborated tu' n).

(** Unsupported: the constructor is defaulted and clang defines it, but
    [defaulted_copy.inits] is [None]. *)
Definition unsupported (tu tu' : translation_unit) (n : name) : bool :=
  defaulted_and_defined tu tu' n && bool_decide (synth tu n = None).

(* Both programs must be the same. *)
#[duplicates(error)]
cpp.prog noelab flags "-std=c++23" prog cpp:{{
  int g;
  enum E { e0, e1 };
  union U { int i; char c; };
  struct M { int m; };
  struct B {
    int b;
    B() = default;
    B(const B&) = default;
    B(B&&) = default;
  };
  struct V { virtual void f() {} int v; };
  struct X : B, V {
    int i;
    const int c = 0;
    mutable int u;
    E e;
    int* p;
    int M::* mp;
    int& r = g;
    M mm;
    U un;
  };

  struct AU { union { int x; char y; }; int z; };  // anonymous union member

  struct NP { decltype(nullptr) np; int k; };      // [Cnull2ptr], not [Cl2r]

  struct N { N() = default; N(N&) = default; };
  struct T { N n; int k; };                   // T::T(T&), no T::T(T&&)


  // Unsupported
  struct A { int a[2]; };                     // array member
  struct CM { const M cm; };                  // move: M(const M&&) is not declared
  struct CO { int x; CO() = default; CO(const CO&) = default; ~CO() {} };
  struct MC { CO co; };                       // move: CO has no move constructor
  struct MU { mutable M m; };                 // copy: M(M&) is not declared
  struct VC { VC() = default; VC(const volatile VC&) {} };
  struct VM { volatile VC m; };               // volatile class member
  // Constructors with unsatisfied constraints are not viable, and cpp2v
  // does not print them: the copy of [C<char>] calls the template, and the
  // move of [C3<char>] calls the copy constructor.
  template <class Z> struct C {
    C();
    C(const C&) requires (sizeof(Z) > 4);
    template <class U> C(const U&);
  };
  struct XC { C<char> c; };
  struct YC : C<char> {};
  template <class Z> struct C3 { C3(); C3(C3&&) requires (sizeof(Z) > 4); C3(const C3&); };
  struct XC3 { C3<char> c; };
  // The copy constructors have different keys. C++ calls the more
  // constrained one, which has no body.
  template <class Z> struct Q {
    Z z;
    Q() = default;
    Q(const Q&) = default;
    Q(const Q&) requires (sizeof(Z) <= 4);
  };
  struct HQ { Q<int> q; };
  inline void copy_q(Q<int>& a) { Q<int> b(a); }
  // Checking these constraints is an error, so no program can call these
  // members. cpp2v drops them and reports no error.
  template <class Z> struct Bad { static_assert(sizeof(Z) == 0); static constexpr bool value = true; };
  constexpr bool nonconst();
  template <class Z> struct SE {
    void he() requires Bad<Z>::value;
    void nc() requires (Z{} == 0 && nonconst());
    void nb() requires (Z{});
  };
  inline SE<char> se;
  // The selected destructor has no body. The other one has a key.
  template <class Z> struct DQ { ~DQ() = default; ~DQ() requires (sizeof(Z) > 0); };
  static_assert(sizeof(DQ<int>) > 0);
  // [W::X] is incomplete here. The defaulted constructor has its own key
  // even when cpp2v cannot check the constraint of the other constructor.
  struct W { struct X; };
  template <class Z> struct QW {
    QW() = default;
    QW(const QW&) = default;
    QW(const QW&) requires (sizeof(typename Z::X) > 0);
  };
  static_assert(sizeof(QW<W>) > 0);
  // Top-level [const] on a parameter is not part of the name, so these two
  // [f] are twins. C++ calls the more constrained one, which has no body.
  template <class Z> concept SC = sizeof(Z) > 0;
  template <class Z> concept BC = SC<Z> && (sizeof(Z) > 1);
  template <class Z> struct A3 {
    int f(int) requires BC<Z>;
    int f(const int x) requires SC<Z> { return x + 1; }
  };
  template struct A3<int>;
  // Both the copy and the move of [X2] call the variadic copy constructor
  // of [B2]. Only the copy has an exact parameter match.
  struct B2 { int b; B2() = default; B2(const B2&, ...) {} };
  struct X2 { B2 b; };
  struct EX { int e; EX() = default; explicit EX(const EX&) = default; };
  struct XE { EX ex; };                       // explicit copy constructor; move: EX has no move constructor
  struct NU { [[no_unique_address]] M m; int k; };
  // Unsupported
  struct LD { long double d; };               // BRiCk does not support long double
  struct KC { int k; KC() = default; KC(const KC&) {} };
  struct KX { KC kc; KX() = default; KX(KX&) = default; }; // KC(KC&) is not declared
}}.

#[duplicates(error), elaborate]
cpp.prog elab flags "-std=c++23" prog cpp:{{
  int g;
  enum E { e0, e1 };
  union U { int i; char c; };
  struct M { int m; };
  struct B {
    int b;
    B() = default;
    B(const B&) = default;
    B(B&&) = default;
  };
  struct V { virtual void f() {} int v; };
  struct X : B, V {
    int i;
    const int c = 0;
    mutable int u;
    E e;
    int* p;
    int M::* mp;
    int& r = g;
    M mm;
    U un;
  };

  struct AU { union { int x; char y; }; int z; };  // anonymous union member

  struct NP { decltype(nullptr) np; int k; };      // [Cnull2ptr], not [Cl2r]

  struct N { N() = default; N(N&) = default; };
  struct T { N n; int k; };                   // T::T(T&), no T::T(T&&)


  // Unsupported
  struct A { int a[2]; };                     // array member
  struct CM { const M cm; };                  // move: M(const M&&) is not declared
  struct CO { int x; CO() = default; CO(const CO&) = default; ~CO() {} };
  struct MC { CO co; };                       // move: CO has no move constructor
  struct MU { mutable M m; };                 // copy: M(M&) is not declared
  struct VC { VC() = default; VC(const volatile VC&) {} };
  struct VM { volatile VC m; };               // volatile class member
  // Constructors with unsatisfied constraints are not viable, and cpp2v
  // does not print them: the copy of [C<char>] calls the template, and the
  // move of [C3<char>] calls the copy constructor.
  template <class Z> struct C {
    C();
    C(const C&) requires (sizeof(Z) > 4);
    template <class U> C(const U&);
  };
  struct XC { C<char> c; };
  struct YC : C<char> {};
  template <class Z> struct C3 { C3(); C3(C3&&) requires (sizeof(Z) > 4); C3(const C3&); };
  struct XC3 { C3<char> c; };
  // The copy constructors have different keys. C++ calls the more
  // constrained one, which has no body.
  template <class Z> struct Q {
    Z z;
    Q() = default;
    Q(const Q&) = default;
    Q(const Q&) requires (sizeof(Z) <= 4);
  };
  struct HQ { Q<int> q; };
  inline void copy_q(Q<int>& a) { Q<int> b(a); }
  // Checking these constraints is an error, so no program can call these
  // members. cpp2v drops them and reports no error.
  template <class Z> struct Bad { static_assert(sizeof(Z) == 0); static constexpr bool value = true; };
  constexpr bool nonconst();
  template <class Z> struct SE {
    void he() requires Bad<Z>::value;
    void nc() requires (Z{} == 0 && nonconst());
    void nb() requires (Z{});
  };
  inline SE<char> se;
  // The selected destructor has no body. The other one has a key.
  template <class Z> struct DQ { ~DQ() = default; ~DQ() requires (sizeof(Z) > 0); };
  static_assert(sizeof(DQ<int>) > 0);
  // [W::X] is incomplete here. The defaulted constructor has its own key
  // even when cpp2v cannot check the constraint of the other constructor.
  struct W { struct X; };
  template <class Z> struct QW {
    QW() = default;
    QW(const QW&) = default;
    QW(const QW&) requires (sizeof(typename Z::X) > 0);
  };
  static_assert(sizeof(QW<W>) > 0);
  // Top-level [const] on a parameter is not part of the name, so these two
  // [f] are twins. C++ calls the more constrained one, which has no body.
  template <class Z> concept SC = sizeof(Z) > 0;
  template <class Z> concept BC = SC<Z> && (sizeof(Z) > 1);
  template <class Z> struct A3 {
    int f(int) requires BC<Z>;
    int f(const int x) requires SC<Z> { return x + 1; }
  };
  template struct A3<int>;
  // Both the copy and the move of [X2] call the variadic copy constructor
  // of [B2]. Only the copy has an exact parameter match.
  struct B2 { int b; B2() = default; B2(const B2&, ...) {} };
  struct X2 { B2 b; };
  struct EX { int e; EX() = default; explicit EX(const EX&) = default; };
  struct XE { EX ex; };                       // explicit copy constructor; move: EX has no move constructor
  struct NU { [[no_unique_address]] M m; int k; };
  // Unsupported
  struct LD { long double d; };               // BRiCk does not support long double
  struct KC { int k; KC() = default; KC(const KC&) {} };
  struct KX { KC kc; KX() = default; KX(KX&) = default; }; // KC(KC&) is not declared
}}.

Example agree_all :
  forallb (agree noelab elab)
    ["M::M(const M&)"; "M::M(M&&)";
     "B::B(const B&)"; "B::B(B&&)";
     "V::V(const V&)"; "V::V(V&&)";
     "X::X(const X&)"; "X::X(X&&)";
     "AU::AU(const AU&)"; "AU::AU(AU&&)";
     "NP::NP(const NP&)"; "NP::NP(NP&&)";
     "T::T(T&)";
     "CM::CM(const CM&)";
     "MC::MC(const MC&)";
     "MU::MU(MU&&)";
     "X2::X2(const X2&)";
     "EX::EX(const EX&)"; "XE::XE(const XE&)";
     "NU::NU(const NU&)"; "NU::NU(NU&&)"]%cpp_name = true.
Proof. vm_compute. reflexivity. Qed.

Example unsupported_all :
  forallb (unsupported noelab elab)
    ["A::A(const A&)"; "A::A(A&&)";
     "CM::CM(CM&&)";
     "MC::MC(MC&&)";
     "MU::MU(const MU&)";
     "VM::VM(const VM&)";
     "XC::XC(const XC&)"; "YC::YC(const YC&)"; "XC3::XC3(XC3&&)";
     "LD::LD(const LD&)"; "KX::KX(KX&)";
     "X2::X2(X2&&)"; "XE::XE(XE&&)";
     (* The synthesized list cannot select a constrained overload by key. *)
     "HQ::HQ(const HQ&)"]%cpp_name = true.
Proof. vm_compute. reflexivity. Qed.

(** Clang initializes the field with the variadic constructor. *)
Example variadic_copy :
  elaborated elab "X2::X2(const X2&)" =
  Some [{| init_path := InitField (Nid "b");
           init_init := Econstructor "B2::B2(const B2&, ...)"
             [core.Emember false (Evar (localname.anon 0) "const X2&") (Nid "b") false "B2"] "B2" |}].
Proof. vm_compute. reflexivity. Qed.

(** Overloads with different constraints have separate entries. The more
    constrained declarations have no body. The selected destructor has no key. *)
Definition has_body (tu : translation_unit) (n : name) : option bool :=
  match tu.(symbols) !! n with
  | Some (Oconstructor c) => Some (if c.(c_body) is None then false else true)
  | Some (Odestructor d) => Some (if d.(d_body) is None then false else true)
  | Some (Omethod m) => Some (if m.(m_body) is None then false else true)
  | _ => None
  end.

Example twins_kept :
  forallb (fun tu =>
    forallb (fun n => bool_decide (has_body tu n = Some false))
      ["Q<int>::Q(const Q<int>&){_ZN1QIiEC1ERKS0_QlestT_Li4E}";
       "DQ<int>::~DQ()"; "A3<int>::f(int){_ZN2A3IiE1fEiQ2BCIT_E}"]%cpp_name &&
    forallb (fun n => bool_decide (has_body tu n = Some true))
      ["Q<int>::Q(const Q<int>&){_ZN1QIiEC1ERKS0_}";
       "DQ<int>::~DQ(){_ZN2DQIiED1Ev}"; "A3<int>::f(int){_ZN2A3IiE1fEiQ2SCIT_E}";
       "QW<W>::QW(const QW<W>&){_ZN2QWI1WEC1ERKS1_}"]%cpp_name)
    [noelab; elab] = true.
Proof. vm_compute. reflexivity. Qed.

Example unsatisfied_not_printed :
  forallb (fun n => bool_decide (noelab.(symbols) !! n = None))
    ["C<char>::C(const C<char>&)"; "C3<char>::C3(C3<char>&&)";
     "SE<char>::he()"; "SE<char>::nc()"; "SE<char>::nb()"]%cpp_name = true.
Proof. vm_compute. reflexivity. Qed.

(** Every defaulted constructor of [noelab] that has a synthesized list and
    a definition in [elab] has the same list as clang. This also covers the
    constructors that the lists above do not name. *)
Definition sweep (tu tu' : translation_unit) : bool :=
  forallb (fun '(n, _) =>
    match synth tu n with
    | Some l => match elaborated tu' n with Some l' => bool_decide (l = l') | None => true end
    | None => true
    end) (namemap.NM.elements tu.(symbols)).

Example sweep_agree : sweep noelab elab = true.
Proof. vm_compute. reflexivity. Qed.
