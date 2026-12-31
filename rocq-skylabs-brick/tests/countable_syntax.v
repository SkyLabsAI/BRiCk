(*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)

(** The instances of [Countable] for the syntax compute. Claude (an AI model
    of Anthropic) wrote this file. *)

Require Import stdpp.countable.
Require Import skylabs.prelude.base.
Require Import skylabs.lang.cpp.syntax.
Require Import skylabs.lang.cpp.syntax.countable.
Require Import skylabs.lang.cpp.model.inductive_pointers.

#[local] Open Scope pstring_scope.

Definition round_trip `{Countable A} (x : A) : option A := decode (encode x).

Goal let t := Tptr (Tnamed (Ninst (Nglobal (Nid "C")) [Atype Tint; Avalue (Eint 1 Tint)])) in
     round_trip t = Some t.
Proof. vm_compute. reflexivity. Qed.

Goal let s := Sseq [Sif None None (Ebool true) (Sreturn (Some (Eint (-3) Tint))) Sbreak;
                    Stry false (Sexpr (Evar "x" Tint)) [Hcatch_all (Sseq [])]] in
     round_trip s = Some s.
Proof. vm_compute. reflexivity. Qed.

(** Two constructors with the same arguments have different codes. *)
Goal encode (Tptr Tint) <> encode (Tref Tint).
Proof. vm_compute. discriminate. Qed.

(** The components of the pointers of the model have instances, not axioms. *)
Goal let o := PTRS_IMPL.o_sub_ Tint 2 in round_trip o = Some o.
Proof. vm_compute. reflexivity. Qed.

(** The names are strings, and the file adds no other instance for strings. *)
Goal Countable PrimString.string.
Proof. let i := constr:(_ : Countable PrimString.string) in lazymatch i with string_countable => exact i end. Qed.
