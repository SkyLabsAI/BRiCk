(*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)
Require Import skylabs.prelude.base.
Require Import skylabs.lang.cpp.syntax.
Require Import skylabs.lang.cpp.syntax.supported.
Require Import skylabs.lang.cpp.parser.
Require Import skylabs.lang.cpp.parser.plugin.cpp2v.

(** * Prvalues that initialize objects which can share their tail padding

Clang and GCC can make different copies when a class prvalue initializes a base
class subobject, a <<[[no_unique_address]]>> member, or the object in a delegating
constructor (CWG 2403). cpp2v prints [Eoverlapping_init] around such a prvalue.
The initializer under the mark is the one of Clang. The cram test
[overlapping_init.t] of cpp2v has all the forms of the initializer. *)

#[check_types]
cpp.prog source flags "-std=c++20 --target=x86_64-linux-gnu" prog cpp:{{
struct S { int *p; char c; S(int *); S(const S &); ~S(); };
S make();

struct Member { [[no_unique_address]] S s; Member() : s(make()) {} };
struct Base : S { Base(int *p) : S(S(p)) {} };
struct Deleg { int x; Deleg(int); Deleg(const Deleg &); Deleg() : Deleg(Deleg(1)) {} };
struct Agg { [[no_unique_address]] S s; int z; };
void aggregate() { Agg a{make(), 1}; }

// No mark: the compilers agree.
struct Plain { S s; Plain() : s(make()) {} };
struct Args { [[no_unique_address]] S s; Args(int *p) : s(p) {} };
}}.

Definition inits (n : name) : list Expr :=
  if source.(symbols) !! n is Some (Oconstructor c) then
    if c.(c_body) is Some (UserDefined (l, _)) then map init_init l else []
  else [].

Definition S_ty : type := "S"%cpp_type.
Definition make_call : Expr :=
  Ecall (Ecast Cfun2ptr (Eglobal "make()"%cpp_name (Tfunction type CC_C Ar_Definite S_ty []))) [].

(** Clang has no copy, and GCC makes one. *)
Goal inits "Member::Member()" = [Eandclean (Eoverlapping_init make_call)].
Proof. vm_compute. reflexivity. Qed.

(** Clang has a copy, and GCC makes none. *)
Goal inits "Base::Base(int* )" =
  [Eandclean (Eoverlapping_init
    (Econstructor "S::S(const S&)"
      [Ematerialize_temp (Ecast (Cnoop (Tconst S_ty))
         (Eexplicit_cast cast_style.functional S_ty (Ecast (Cctor S_ty)
           (Econstructor "S::S(int* )"
              [Ecast Cl2r (Evar "p" "int*")] S_ty)))) Lvalue]
      S_ty))].
Proof. vm_compute. reflexivity. Qed.

Goal (if inits "Deleg::Deleg()" is [Eandclean (Eoverlapping_init (Econstructor n [_] _))] then Some n else None) =
  Some "Deleg::Deleg(const Deleg&)"%cpp_name.
Proof. vm_compute. reflexivity. Qed.

Goal match source.(symbols) !! "aggregate()"%cpp_name with
  | Some (Ofunction f) =>
      if f.(f_body) is Some (Impl (Sseq [Sdecl [Dvar _ _ (Some (Eandclean (Einitlist es _ _)))]]))
      then es else []
  | _ => []
  end = [Eoverlapping_init make_call; Eint 1 Tint].
Proof. vm_compute. reflexivity. Qed.

Goal inits "Plain::Plain()" = [Eandclean make_call].
Proof. vm_compute. reflexivity. Qed.
Goal (if inits "Args::Args(int* )" is [Econstructor n _ _] then Some n else None) = Some "S::S(int* )"%cpp_name.
Proof. vm_compute. reflexivity. Qed.

(** ** The type and the comparison *)

Goal type_of (Eoverlapping_init make_call) = S_ty.
Proof. vm_compute. reflexivity. Qed.
Goal valcat_of (Eoverlapping_init make_call) = Prvalue.
Proof. vm_compute. reflexivity. Qed.
Goal bool_decide (Eoverlapping_init make_call = make_call) = false.
Proof. vm_compute. reflexivity. Qed.
Goal bool_decide (Eoverlapping_init make_call = Eoverlapping_init make_call) = true.
Proof. vm_compute. reflexivity. Qed.

(** ** The report: no rule covers the node *)

Eval vm_compute in
  supported.report.run source ["Member::Member()"; "Plain::Plain()"]%pstring.
