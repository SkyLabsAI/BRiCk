(*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)
Require Import skylabs.prelude.base.
Require Import skylabs.lang.cpp.syntax.
Require Import skylabs.lang.cpp.semantics.
Require Import skylabs.lang.cpp.parser.
Require Import skylabs.lang.cpp.parser.plugin.cpp2v.

(** * Initializers of pointers to a typedef that lowers the alignment

<<I1 *>> and <<int *>> are the same type in C++. A pointer to <<int>> gives a proof
the alignment 4 of its target. The initializers below have the address of a member
of the type <<I1>>. So cpp2v must print a no-op cast, which asks for a proof of the
alignment. *)

#[check_types]
cpp.prog source flags "-std=c++20 --target=x86_64-linux-gnu -w" prog cpp:{{
typedef int I1 __attribute__((aligned(1)));
struct Low { I1 k; };
extern Low l;

struct Default { int *p = &l.k; Default() {} };
struct Aggregate { int *p = &l.k; };
struct Indirect {
  union { int *p; int i; };
  Indirect() : p(&l.k) {}
};
struct __attribute__((packed)) Packed { int *p = &l.k; };
union Union { int *p; int i; };

void aggregate() { Aggregate a{}; }
void union_member() { Union u{&l.k}; }
void braces_pointer() { int *p{&l.k}; }
void parentheses() { int *p(&l.k); }
void packed_assignment(Packed &p) { p.p = &l.k; }
struct __attribute__((packed)) PackedVolatile { int *volatile p; };
void packed_volatile_assignment(PackedVolatile &p) { p.p = &l.k; }
void volatile_assignment(int *volatile &p) { p = &l.k; }
void default_argument(int *p = {&l.k});
void call_default_argument() { default_argument(); }
}}.

Definition checked_pointer : Expr :=
  Ecast (Cnoop (Tptr Tint)) (Ecast (Cnoop (Tptr (Trealigned 1 Tint)))
    (Eaddrof (Emember false (Eglobal "l"%cpp_name "Low"%cpp_type)
       (Field (field_name.Id "k"%pstring) false (Trealigned 1 Tint))))).

(** The initializer of the variable in a function. *)
Definition variable (n : name) : option Expr :=
  if source.(symbols) !! n is Some (Ofunction f) then
    if f.(f_body) is Some (Impl (Sseq [Sdecl [Dvar _ _ e]])) then e else None
  else None.

(** The initializers of the members in a constructor. *)
Definition members (n : name) : list Expr :=
  if source.(symbols) !! n is Some (Oconstructor c) then
    if c.(c_body) is Some (UserDefined (inits, _)) then map init_init inits else []
  else [].

(** The types and the default initializers of the members in a class. *)
Definition defaults (n : name) : list (type * option Expr) :=
  if source.(types) !! n is Some (Gstruct s) then map (fun m => (mem_type m, mem_init m)) s.(s_fields)
  else [].

(** The value of the assignment in a function. *)
Definition assigned (n : name) : option Expr :=
  if source.(symbols) !! n is Some (Ofunction f) then
    if f.(f_body) is Some (Impl (Sseq [Sexpr (Eassign _ e _)])) then Some e else None
  else None.

(** The result, or the argument of the call, in a function. *)
Definition result (n : name) : option Expr :=
  if source.(symbols) !! n is Some (Ofunction f) then
    match f.(f_body) with
    | Some (Impl (Sseq [Sreturn (Some e)])) => Some e
    | Some (Impl (Sseq [Sexpr (Ecall _ [e])])) => Some e
    | _ => None
    end
  else None.

Goal members "Default::Default()"%cpp_name = [checked_pointer].
Proof. vm_compute. reflexivity. Qed.
Goal defaults "Default"%cpp_name =
  [(Tptr Tint, Some checked_pointer)].
Proof. vm_compute. reflexivity. Qed.
Goal defaults "Packed"%cpp_name = [(Trealigned 1 (Tptr Tint), Some checked_pointer)].
Proof. vm_compute. reflexivity. Qed.
Goal members "Indirect::Indirect()"%cpp_name = [checked_pointer].
Proof. vm_compute. reflexivity. Qed.
Goal assigned "packed_assignment(Packed&)"%cpp_name = Some checked_pointer.
Proof. vm_compute. reflexivity. Qed.
(** The object is volatile. Its new value has no qualifiers. *)
Goal assigned "packed_volatile_assignment(PackedVolatile&)"%cpp_name = Some checked_pointer.
Proof. vm_compute. reflexivity. Qed.
Goal assigned "volatile_assignment(int*volatile&)"%cpp_name = Some checked_pointer.
Proof. vm_compute. reflexivity. Qed.
Goal result "call_default_argument()"%cpp_name = Some (Eimplicit checked_pointer).
Proof. vm_compute. reflexivity. Qed.

Goal variable "aggregate()"%cpp_name =
  Some (Einitlist [checked_pointer] None "Aggregate"%cpp_type).
Proof. vm_compute. reflexivity. Qed.
Goal variable "union_member()"%cpp_name =
  Some (Einitlist_union (Nid "p"%pstring) (Some checked_pointer) "Union"%cpp_type).
Proof. vm_compute. reflexivity. Qed.
Goal map variable ["braces_pointer()"; "parentheses()"]%cpp_name =
  [Some checked_pointer; Some checked_pointer].
Proof. vm_compute. reflexivity. Qed.
