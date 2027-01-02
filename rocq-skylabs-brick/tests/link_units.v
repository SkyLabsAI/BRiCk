Require Import skylabs.lang.cpp.parser.
Require Import skylabs.lang.cpp.semantics.link_check.
Require Import skylabs.lang.cpp.syntax.mangle.
Require Import skylabs.lang.cpp.syntax.short_name.
Require skylabs_brick.tests.unit_a.
Require skylabs_brick.tests.unit_b.
Require skylabs_brick.tests.plain_a.
Require skylabs_brick.tests.plain_b.
Require skylabs_brick.tests.unit_a_header.
Require skylabs_brick.tests.unit_b_header.

Example distinct_units :
  link_check [unit_a.source; unit_b.source] = [] /\
  has_symbol unit_a.source "[a.cpp]k" = true /\
  has_symbol unit_a.source "[a.cpp]s(int)" = true /\
  has_symbol unit_a.source "[a.cpp]s(int)::v" = true /\
  has_symbol unit_b.source "[b.cpp](anonymous namespace)::g()" = true.
Proof. vm_compute. repeat split. Qed.

Example no_unit_id :
  link_check [plain_a.source; plain_b.source] =
    [Lsymbol_mismatch "(anonymous namespace)::g()";
     Lsymbol_mismatch "s(int)"; Lsymbol_mismatch "k";
     Linternal_shared "(anonymous namespace)::g()"; Linternal_shared "s(int)";
     Linternal_shared "s(int)::v"; Linternal_shared "k"].
Proof. vm_compute. reflexivity. Qed.

Example shared_header :
  link_check [unit_a.source; unit_b_header.source] = [] /\
  has_symbol unit_a.source "[a.cpp]h()" = true /\
  has_symbol unit_b_header.source "[b.cpp]h()" = true /\
  has_symbol unit_a.source "[a.cpp](anonymous namespace)::f()" = true /\
  has_symbol unit_b_header.source "[b.cpp](anonymous namespace)::x" = true /\
  is_Some (unit_a.source.(types) !! "[a.cpp](anonymous namespace)::T"%cpp_name) /\
  is_Some (unit_b_header.source.(types) !! "[b.cpp](anonymous namespace)::T"%cpp_name).
Proof. vm_compute. repeat split; eexists; reflexivity. Qed.

(** Without pruning both units contain the external inline function [shared].
    [Lsymbol_mismatch] is correct because each definition calls a different [h]. *)
Example shared_inline :
  link_check [unit_a_header.source; unit_b_header.source] = [Lsymbol_mismatch "shared()"].
Proof. vm_compute. reflexivity. Qed.

Example internal_links :
  List.forallb (fun '(n, li) =>
    bool_decide (mangle_link li n = Some li.(li_symbol))) unit_a.source.(symbol_links) = true.
Proof. vm_compute. reflexivity. Qed.

Example static_operator :
  check_name (Build_link_info "_ZN1nngENS_1SE" true true false None)
    "n::[a.cpp]operator-(n::S)" = Verified.
Proof. vm_compute. reflexivity. Qed.

Example external_mark :
  check_name (Build_link_info "_ZL1si" true false false None) "[a.cpp]s(int)" =
    Wrong "internal linkage".
Proof. vm_compute. reflexivity. Qed.

Example short_names :
  short_name "f([a.cpp]@0, N::[a.cpp]@1)" [] = "f([]@0, N::[]@1)"%cpp_name /\
  short_name "[a.cpp]s(int)::v" [] = "s(int)::v"%cpp_name /\
  short_name "[a.cpp](anonymous namespace)::g()" [] = "(anonymous namespace)::g()"%cpp_name /\
  short_name "n::[a.cpp]s([a.cpp](anonymous namespace)::T)" [] =
    "n::s((anonymous namespace)::T)"%cpp_name.
Proof. vm_compute. repeat split. Qed.

Require Import skylabs.lang.cpp.parser.plugin.cpp2v.

(** Clang reuses the same type number in each unit. *)
cpp.prog unnamed_a flags "-std=c++20" prog cpp:{{ struct { int a; } *p; }}.
cpp.prog unnamed_b flags "-std=c++20" prog cpp:{{ struct { int a; } *q; }}.

Example unnamed_units :
  link_check [unnamed_a; unnamed_b] =
    [Linternal_shared "[]@0::<ctor>()"; Linternal_shared "[]@0"] /\
  has_symbol unnamed_a "p" = true /\ has_symbol unnamed_b "q" = true /\
  unnamed_a.(dropped_symbols) = [] /\ unnamed_b.(dropped_symbols) = [].
Proof. vm_compute. repeat split. Qed.

Require skylabs_brick.tests.marked_a.
Require skylabs_brick.tests.marked_b.

(** The index has the unit id even when the record comes from a header. *)
Example marked_units :
  link_check [marked_a.source; marked_b.source] = [] /\
  marked_a.source.(dropped_symbols) = [] /\ marked_b.source.(dropped_symbols) = [] /\
  is_Some (marked_a.source.(types) !! "[a.cpp]@0"%cpp_name) /\
  is_Some (marked_b.source.(types) !! "[b.cpp]@0"%cpp_name).
Proof. vm_compute. repeat split; eexists; reflexivity. Qed.

(** A unit has no symbol for an enum. *)
cpp.prog enum_a flags "-std=c++20" prog cpp:{{ namespace { enum E { e }; } int f() { return e; } }}.
cpp.prog enum_b flags "-std=c++20" prog cpp:{{ namespace { enum E { e }; } int g() { return e; } }}.

Example internal_types :
  link_check [enum_a; enum_b] =
    [Linternal_shared "(anonymous namespace)::E::e"; Linternal_shared "(anonymous namespace)::E"].
Proof. vm_compute. reflexivity. Qed.
