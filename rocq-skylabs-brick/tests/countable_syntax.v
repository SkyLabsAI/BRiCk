(*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)

(** The types of the syntax have instances of [Countable]. Claude (an AI model
    of Anthropic) wrote this file. *)

Require Import stdpp.countable.
Require Import skylabs.prelude.base.
Require Import skylabs.lang.cpp.syntax.
Require Import skylabs.lang.cpp.syntax.countable.
Require Import skylabs.lang.cpp.model.inductive_pointers.

#[local] Open Scope pstring_scope.

(** The recursive types, and types that use them. The instances are opaque:
    they do not compute. *)
Goal Countable name * Countable type * Countable Expr * Countable Stmt.
Proof. repeat split; apply _. Qed.

Goal Countable ObjValue * Countable GlobDecl * Countable abi.t.
Proof. repeat split; apply _. Qed.

(** The pointers of the model use these instances. *)
Goal Countable PTRS_IMPL.ptr * Countable PTRS_IMPL.offset.
Proof. split; apply _. Qed.

(** The names are strings, and the file adds no other instance for strings. *)
Goal Countable PrimString.string.
Proof. let i := constr:(_ : Countable PrimString.string) in lazymatch i with string_countable => exact i end. Qed.
