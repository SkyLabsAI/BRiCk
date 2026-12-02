(*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)
(** Regression test: two translation units that include the same class
    definition are compatible, also when only one of them defines the
    <<virtual>> destructor.

    cpp2v prints [s_delete] (the deallocation function that the definition of
    a <<virtual>> destructor selects, <https://eel.is/c++draft/class.dtor#15>)
    only in a translation unit that defines the destructor. Before
    [Struct_le], [GlobDecl_le] compared class definitions with equality, so
    [unit1 ⊧ σ] and [unit2 ⊧ σ] gave [False] (brick-lean reproducer bk53,
    "Side finding"). *)
Require Import skylabs.lang.cpp.parser.
Require Import skylabs.lang.cpp.parser.plugin.cpp2v.
Require Import skylabs.lang.cpp.semantics.
Require Import skylabs.lang.cpp.logic.new_delete.

(* Both units have the same class definitions, as from one header. *)
cpp.prog unit1 flags "-std=c++23 --target=x86_64-linux-gnu" prog cpp:{{
struct B { virtual ~B(); };
struct D : B { };
struct I { virtual ~I() {} };
struct P { int x; };
struct Q { int x; ~Q(); };
struct M { static void operator delete(void*); virtual ~M(); };
struct T { virtual void f(); virtual ~T() = default; };
struct K { virtual void f(); };
void test() {}
// The destructors of B and M are not defined in this unit.
void delete_b(B* b) { delete b; }
void global_delete_m(M* m) { ::delete m; }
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
B::~B() {}
Q::~Q() {}
M::~M() {}
void K::f() {}
void use() { D d; P p; P p2 = p; p2 = p; T t; K k; K k2 = k; delete new D; delete new T; }
}}.

#[local] Definition st (tu : translation_unit) (n : globname) : option Struct :=
  match tu.(types) !! n with Some (Gstruct s) => Some s | _ => None end.

#[local] Definition classes : list globname :=
  ["B"; "D"; "I"; "P"; "Q"; "M"; "T"; "K"]%cpp_name.

(** The units disagree on [s_delete] of [B], [D], [M] and [T]. The destructor
    of each is virtual and defined (explicitly or implicitly) in [unit2] only. *)
Example s_delete_differs :
  map (fun n => (option_map s_delete (st unit1 n), option_map s_delete (st unit2 n))) classes =
  [(Some None, Some (Some "operator delete(void*, unsigned long)"%cpp_name));
   (Some None, Some (Some "operator delete(void*, unsigned long)"%cpp_name));
   (Some (Some "operator delete(void*, unsigned long)"%cpp_name),
    Some (Some "operator delete(void*, unsigned long)"%cpp_name));
   (Some None, Some None);
   (Some None, Some None);
   (Some None, Some (Some "M::operator delete(void*)"%cpp_name));
   (Some None, Some (Some "operator delete(void*, unsigned long)"%cpp_name));
   (Some None, Some None)].
Proof. vm_compute. reflexivity. Qed.

(** All other fields are the same in the two units. *)
Example other_fields_agree :
  map (fun n => option_map Struct_clear_delete (st unit1 n)) classes =
  map (fun n => option_map Struct_clear_delete (st unit2 n)) classes.
Proof. vm_compute. reflexivity. Qed.

(** Each class of [unit1] is below the same class of [unit2]. *)
Example unit1_types_le_unit2 :
  (sub_module_mismatch.compute unit1 unit2).(sub_module_mismatch.type_mismatches) = [].
Proof. vm_compute. reflexivity. Qed.

(** So there is a [genv] for both units. The type table of [unit2] contains
    the type table of [unit1]. *)
Example unit1_unit2_compatible :
  type_table_le unit1.(types) unit2.(types).
Proof.
  apply (bool_decide_eq_true_1 (type_table_le unit1.(types) unit2.(types))). vm_compute. reflexivity.
Qed.

(** [delete_for] gives no deallocation function for [B] in [unit1], because
    [s_delete] is not known there. [unit2] gives the function that the
    destructor selects. <<::delete>> does not depend on [s_delete]. *)
Example delete_for_unknown :
  delete_operator.delete_for unit1 false "operator delete(void*, unsigned long)" "B" = None.
Proof. vm_compute. reflexivity. Qed.

Example delete_for_known :
  delete_operator.delete_for unit2 false "operator delete(void*, unsigned long)" "M" =
    Some ("M::operator delete(void*)"%cpp_name, delete_operator.mk None false false).
Proof. vm_compute. reflexivity. Qed.

Example delete_for_global :
  is_Some (delete_operator.delete_for unit1 true "operator delete(void*, unsigned long)" "M").
Proof. vm_compute. eexists. reflexivity. Qed.
