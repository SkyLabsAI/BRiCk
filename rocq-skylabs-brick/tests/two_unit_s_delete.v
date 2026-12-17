(*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)
(** Regression test: two translation units that include the same class
    definition give the same [GlobDecl], also when only one of them defines
    the <<virtual>> destructor.

    [s_delete] (and [o_delete]) is the deallocation function that the
    definition of a <<virtual>> destructor selects
    (<https://eel.is/c++draft/class.dtor#15>). Clang selects it only in a
    translation unit that defines the destructor. cpp2v now does the same
    lookup in each translation unit. Before, [unit1] had [s_delete = None],
    and [unit1 ⊧ σ] and [unit2 ⊧ σ] gave [False], because [GlobDecl_le]
    compares class definitions with equality (brick-lean reproducer bk53,
    "Side finding"). *)
Require Import skylabs.lang.cpp.parser.
Require Import skylabs.lang.cpp.parser.plugin.cpp2v.
Require Import skylabs.lang.cpp.semantics.
Require Import skylabs.lang.cpp.logic.new_delete.

(* Both units have the same class definitions, as from one header. [O] and
   [PO] have a bit-field, so cpp2v prints them as opaque records. [PB], [PA]
   (and [PD], which inherits it), [FR] and [PO] have a private or protected
   [operator delete]; [AL] is over-aligned. *)
cpp.prog unit1 flags "-std=c++23 --target=x86_64-linux-gnu" prog cpp:{{
struct B { virtual ~B(); };
struct D : B { };
struct I { virtual ~I() {} };
struct P { int x; };
struct Q { int x; ~Q(); };
struct M { static void operator delete(void*); virtual ~M(); };
struct T { virtual void f(); virtual ~T() = default; };
struct K { virtual void f(); };
struct O { int b : 3; static void operator delete(void*); virtual ~O(); };
class PB { static void operator delete(void*); public: virtual ~PB(); };
struct PA { virtual ~PA(); protected: static void operator delete(void*); };
struct PD : PA { ~PD(); };
class FR { friend void g(); static void operator delete(void*); public: virtual ~FR(); };
struct PO { int b : 3; virtual ~PO(); private: static void operator delete(void*); };
struct alignas(64) AL { virtual ~AL(); };
struct DL { virtual ~DL() = delete; };
template <class T> struct TT { static void operator delete(void*); virtual ~TT(); };
struct UT { TT<int> m; };
namespace ns { struct NB { virtual ~NB(); }; }
void test() {}
// The destructors of B and M are not defined in this unit.
void delete_b(B* b) { delete b; }
void delete_m(M* m) { delete m; }
}}.

cpp.prog unit2 flags "-std=c++23 --target=x86_64-linux-gnu" prog cpp:{{
struct B { virtual ~B(); };
struct D : B { };
struct I { virtual ~I() {} };
struct P { int x; };
struct Q { int x; ~Q(); };
struct M { static void operator delete(void*); virtual ~M(); };
struct T { virtual void f(); virtual ~T() = default; };
struct K { virtual void f(); };
struct O { int b : 3; static void operator delete(void*); virtual ~O(); };
class PB { static void operator delete(void*); public: virtual ~PB(); };
struct PA { virtual ~PA(); protected: static void operator delete(void*); };
struct PD : PA { ~PD(); };
class FR { friend void g(); static void operator delete(void*); public: virtual ~FR(); };
struct PO { int b : 3; virtual ~PO(); private: static void operator delete(void*); };
struct alignas(64) AL { virtual ~AL(); };
struct DL { virtual ~DL() = delete; };
template <class T> struct TT { static void operator delete(void*); virtual ~TT(); };
struct UT { TT<int> m; };
namespace ns { struct NB { virtual ~NB(); }; }
B::~B() {}
Q::~Q() {}
M::~M() {}
O::~O() {}
PB::~PB() {}
PA::~PA() {}
PD::~PD() {}
FR::~FR() {}
PO::~PO() {}
AL::~AL() {}
template <> TT<int>::~TT() {}
ns::NB::~NB() {}
void local() { struct LC { virtual ~LC() {} }; LC l; }
void K::f() {}
void use() { D d; P p; P p2 = p; p2 = p; T t; K k; K k2 = k; delete new D; delete new T; }
}}.

#[local] Definition classes : list globname :=
  ["B"; "D"; "I"; "P"; "Q"; "M"; "T"; "K"; "O"; "PB"; "PA"; "PD"; "FR"; "PO"; "AL"; "DL"; "TT<int>"; "ns::NB"]%cpp_name.

(** Each class has the same [GlobDecl] in the two units. *)
Example same_classes :
  map (fun n => unit1.(types) !! n) classes = map (fun n => unit2.(types) !! n) classes.
Proof. vm_compute. reflexivity. Qed.

(** So the type table of [unit1] is in the type table of [unit2]. *)
Example unit1_types_le_unit2 :
  (sub_module_mismatch.compute unit1 unit2).(sub_module_mismatch.type_mismatches) = [].
Proof. vm_compute. reflexivity. Qed.

#[local] Definition delete_of (tu : translation_unit) (n : globname) : option (option obj_name) :=
  match tu.(types) !! n with
  | Some (Gstruct s) => Some s.(s_delete)
  | Some (Gopaque o) => Some o.(o_delete)
  | _ => None
  end.

(** [unit1] knows the deallocation functions of the destructors that it does
    not define. A class without a <<virtual>> destructor has none. *)
Example delete_in_unit1 :
  map (delete_of unit1) classes =
  [Some (Some "operator delete(void*, unsigned long)"%cpp_name);
   Some (Some "operator delete(void*, unsigned long)"%cpp_name);
   Some (Some "operator delete(void*, unsigned long)"%cpp_name);
   Some None;
   Some None;
   Some (Some "M::operator delete(void*)"%cpp_name);
   Some (Some "operator delete(void*, unsigned long)"%cpp_name);
   Some None;
   Some (Some "O::operator delete(void*)"%cpp_name);
   (* A private or protected [operator delete] is accessible in the destructor. *)
   Some (Some "PB::operator delete(void*)"%cpp_name);
   Some (Some "PA::operator delete(void*)"%cpp_name);
   Some (Some "PA::operator delete(void*)"%cpp_name);
   Some (Some "FR::operator delete(void*)"%cpp_name);
   Some (Some "PO::operator delete(void*)"%cpp_name);
   Some (Some "operator delete(void*, unsigned long, enum std::align_val_t)"%cpp_name);
   (* A deleted destructor has no deallocation function. *)
   Some None;
   (* A class template specialization, and a class in a namespace. *)
   Some (Some "TT<int>::operator delete(void*)"%cpp_name);
   Some (Some "operator delete(void*, unsigned long)"%cpp_name)].
Proof. vm_compute. reflexivity. Qed.

(** <<delete m>> in [unit1] calls <<M::operator delete>>. *)
Example delete_for_unit1 :
  delete_operator.delete_for unit1 false "operator delete(void*, unsigned long)" "M" =
    Some ("M::operator delete(void*)"%cpp_name, delete_operator.mk None false false).
Proof. vm_compute. reflexivity. Qed.

(* [unit0] has no <<new>> or <<delete>> expression. The lookup for [B] and [AL]
   declares the global deallocation functions, so cpp2v prints them, and
   [delete_for] finds them in [unit0]. *)
cpp.prog unit0 flags "-std=c++23 --target=x86_64-linux-gnu" prog cpp:{{
struct B { virtual ~B(); };
struct alignas(64) AL { virtual ~AL(); };
void test() {}
}}.

Example delete_for_unit0 :
  delete_operator.delete_for unit0 false "operator delete(void*, unsigned long)" "B" =
    Some ("operator delete(void*, unsigned long)"%cpp_name, delete_operator.mk None true false).
Proof. vm_compute. reflexivity. Qed.

Example delete_for_unit0_aligned :
  is_Some (delete_operator.delete_for unit0 false "operator delete(void*, unsigned long)" "AL").
Proof. vm_compute. eexists. reflexivity. Qed.

(* cpp2v refuses a unit where its own lookup selects a type-aware
   <<operator delete>> (Clang's implementation of P2719): such a declaration can come after
   the definition of the destructor in another unit, where Clang selects a
   different function, so cpp2v cannot know which function the program calls. *)
Fail cpp.prog type_aware flags "-std=c++23 --target=x86_64-linux-gnu -Wno-ext-cxx-type-aware-allocators" prog cpp:{{
#include <new>
#include <type_traits>
struct TA { virtual ~TA(); };
template <class T> void *operator new(std::type_identity<T>, std::size_t, std::align_val_t);
template <class T> void operator delete(std::type_identity<T>, void *, std::size_t, std::align_val_t) noexcept;
}}.
