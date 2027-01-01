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

(** * Initializers of pointers and references to a typedef that raises the alignment

A pointer or a reference to <<I64>> gives a proof the alignment 64 of the
referent. The initializers below have the address of an <<int>>, or an <<int>>.
So cpp2v must print a no-op cast, which asks for a proof of the alignment. *)

#[check_types]
cpp.prog source flags "-std=c++20 --target=x86_64-linux-gnu -w" prog cpp:{{
typedef int I64 __attribute__((aligned(64)));
extern int k;

struct Default { I64 *p = &k; I64 &r = k; Default() {} };
struct Aggregate { I64 *p = &k; I64 &r = k; };
struct Indirect {
  union { I64 *p; int i; };
  struct { I64 &r; };
  Indirect() : p(&k), r(k) {}
};
struct __attribute__((packed)) Packed { I64 *p = &k; };
union Union { I64 *p; int i; };

void aggregate() { Aggregate a{}; }
void union_member() { Union u{&k}; }
void braces_pointer() { I64 *p{&k}; }
void braces_reference() { I64 &r{k}; }
void parentheses() { I64 *p(&k); }
void packed_assignment(Packed &p) { p.p = &k; }
struct __attribute__((packed)) PackedVolatile { I64 *volatile p; };
void packed_volatile_assignment(PackedVolatile &p) { p.p = &k; }
void volatile_assignment(I64 *volatile &p) { p = &k; }
void default_argument(I64 *p = {&k});
void call_default_argument() { default_argument(); }

int &get() { return k; }
I64 &get();
I64 &direct_call() { return get(); }
I64 &indirect_call() { return (0, get)(); }
struct Method { I64 &get(); };
I64 &method_call(Method &m) { return m.get(); }
I64 &member_pointer_call(Method &m) { return (m.*(0, &Method::get))(); }
int &Method::get() { return k; }
}}.

Definition checked_pointer : Expr :=
  Ecast (Cnoop (Tptr (Trealigned 64 Tint))) (Eaddrof (Eglobal "k"%cpp_name Tint)).
Definition checked_reference : Expr :=
  Ecast (Cnoop (Tref (Trealigned 64 Tint))) (Eglobal "k"%cpp_name Tint).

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

Goal members "Default::Default()"%cpp_name = [checked_pointer; checked_reference].
Proof. vm_compute. reflexivity. Qed.
Goal defaults "Default"%cpp_name =
  [(Tptr (Trealigned 64 Tint), Some checked_pointer);
   (Tref (Trealigned 64 Tint), Some checked_reference)].
Proof. vm_compute. reflexivity. Qed.
(** The pointer has the alignment 1, and its pointee has 64. *)
Goal defaults "Packed"%cpp_name =
  [(Trealigned 1 (Tptr (Trealigned 64 Tint)), Some checked_pointer)].
Proof. vm_compute. reflexivity. Qed.
Goal members "Indirect::Indirect()"%cpp_name = [checked_pointer; checked_reference].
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
  Some (Einitlist [Edefault_init checked_pointer; Edefault_init checked_reference] None "Aggregate"%cpp_type).
Proof. vm_compute. reflexivity. Qed.
Goal variable "union_member()"%cpp_name =
  Some (Einitlist_union (Nid "p"%pstring) (Some checked_pointer) "Union"%cpp_type).
Proof. vm_compute. reflexivity. Qed.
Goal map variable ["braces_pointer()"; "parentheses()"]%cpp_name =
  [Some checked_pointer; Some checked_pointer].
Proof. vm_compute. reflexivity. Qed.
Goal variable "braces_reference()"%cpp_name = Some checked_reference.
Proof. vm_compute. reflexivity. Qed.

(** ** Functions with declarations that have different alignments

cpp2v prints the type in the definition, and a direct call converts the result.
Another use of the name is refused if it sees a type with other alignments. *)

Goal result "direct_call()"%cpp_name =
  Some (Ecast (Cnoop (Tref (Trealigned 64 Tint)))
    (Ecall (Ecast Cfun2ptr (Eglobal "get()"%cpp_name (Tfunction type CC_C Ar_Definite (Tref Tint) []))) [])).
Proof. vm_compute. reflexivity. Qed.
Goal if result "indirect_call()"%cpp_name is Some (Ecall (Ecast Cfun2ptr (Ecomma _ (Eunsupported _ _))) [])
     then True else False.
Proof. vm_compute. exact I. Qed.
Goal if result "method_call(Method&)"%cpp_name is Some (Ecast (Cnoop (Tref (Trealigned 64 Tint))) (Emember_call _ (inl _) _ _))
     then True else False.
Proof. vm_compute. exact I. Qed.
Goal if result "member_pointer_call(Method&)"%cpp_name is Some (Emember_call _ (inr (Ecomma _ (Eunsupported _ _))) _ _)
     then True else False.
Proof. vm_compute. exact I. Qed.
