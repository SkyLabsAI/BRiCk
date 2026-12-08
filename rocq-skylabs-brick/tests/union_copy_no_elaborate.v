(*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)

(** The defaulted copy/move operations of a union, without elaboration.

    cpp2v prints them as [Defaulted], and [wp_union_copy] gives them their
    meaning. That rule cannot describe some unions, and their operations must
    have no body. <<union_copy_bodies.t>> tests this with elaboration. Without
    elaboration, no operation has a body in clang's AST, but the same checks
    must apply. *)

Require Import skylabs.lang.cpp.parser.
Require Import skylabs.lang.cpp.parser.plugin.cpp2v.

cpp.prog source prog cpp:{{
  union U { int a; char b; };

  // A const member: the constructors are [Defaulted], and the assignment
  // operators are deleted.
  union K { const int a; };

  // Members that are not const but have const subobjects: no body.
  struct P { const int i; int j; };
  union A { const int a[2]; int x; };
  union Q { P p; int x; };

  // A [[no_unique_address]] member: no body.
  struct T { T() = default; int a; private: char b; };
  union N { [[no_unique_address]] T t; int i; };
}}.

(** The constructors of [cls] from a reference to [cls], and whether they have
    a body. *)
Definition copy_move_ctors (cls : name) : list (option bool) :=
  let has_body ty :=
    match source.(symbols) !! Nscoped cls (Nctor [ty]) with
    | Some (Oconstructor c) => Some (if c.(c_body) is Some _ then true else false)
    | _ => None
    end
  in
  [has_body (Tref (Tconst (Tnamed cls))); has_body (Trv_ref (Tnamed cls))].

Example U_ctors : copy_move_ctors "U" = [Some true; Some true].
Proof. vm_compute. reflexivity. Qed.
Example K_ctors : copy_move_ctors "K" = [Some true; Some true].
Proof. vm_compute. reflexivity. Qed.

Example A_ctors : copy_move_ctors "A" = [Some false; Some false].
Proof. vm_compute. reflexivity. Qed.
Example Q_ctors : copy_move_ctors "Q" = [Some false; Some false].
Proof. vm_compute. reflexivity. Qed.
Example N_ctors : copy_move_ctors "N" = [Some false; Some false].
Proof. vm_compute. reflexivity. Qed.
