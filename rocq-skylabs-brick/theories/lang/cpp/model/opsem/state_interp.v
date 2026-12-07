(*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)

(** * The state interpretation of the abstract machine

[StateInterp] connects the memory of the machine ([MachineMem]) to the
predicates of the logic ([CPP_LOGIC]). It is the interface between the model
of the weakest preconditions (this directory) and a model of the points-to
predicates (for example, [model/simple_pred.v]).

Each law is a law of the Iris state interpretation: it uses the
authoritative part [mem_interp m] and a fragment that the logic owns. *)

Require Import iris.program_logic.weakestpre.
Require Import skylabs.iris.extra.proofmode.proofmode.

Require Import skylabs.lang.cpp.logic.
Require Import skylabs.lang.cpp.model.opsem.machine.

Class StateInterp `{!cpp_logic thread_info Σ} (σ : genv) {MM : MachineMem} : Type :=
{ mem_interp : mem -> iProp Σ

  (** A load gives a value that represents the value of the points-to
      predicate. *)
; mem_interp_load : forall m ty q p v,
    ⎡mem_interp m⎤ -∗ tptsto ty q p v -∗
    [| (exists w, mem_load σ m ty p w) /\
       (forall w, mem_load σ m ty p w -> val_related ty v w) |]

  (** A store needs the full mutable ownership of the object. The new
      points-to predicate has each value that the machine value represents. *)
; mem_interp_store : forall m ty c p v0 w,
    ⎡mem_interp m⎤ -∗ tptsto ty (cQp.mut 1) p v0 -∗
    [| exists m', mem_store σ m ty c p w m' |] ∗
    (∀ m' v, [| mem_store σ m ty c p w m' |] -∗ [| val_related ty v w |] ==∗
       ⎡mem_interp m'⎤ ∗ tptsto ty (cQp.mk c 1) p v)

  (** An allocation gives an uninitialized object. *)
; mem_interp_alloc : forall m ty p m',
    mem_alloc σ m ty p m' ->
    ⎡mem_interp m⎤ ==∗ ⎡mem_interp m'⎤ ∗ tptsto ty (cQp.mut 1) p Vundef

  (** A deallocation needs the full ownership of the object. *)
; mem_interp_free : forall m ty c p v,
    ⎡mem_interp m⎤ -∗ tptsto ty (cQp.mk c 1) p v -∗
    [| exists m', mem_free σ m ty p m' |] ∗
    (∀ m', [| mem_free σ m ty p m' |] ==∗ ⎡mem_interp m'⎤)

  (** The operators that depend on the memory. *)
; mem_interp_binop : forall m tu tu' o t1 t2 t v1 v2 v',
    sub_module tu tu' ->
    ⎡mem_interp m⎤ -∗ eval_binop_impure tu o t1 t2 t v1 v2 v' -∗
    [| mem_binop σ m tu' o t1 t2 t v1 v2 v' |]
}.
#[global] Arguments StateInterp {_ _ _} _ {_}.
#[global] Arguments mem_interp {_ _ _ _ _ _} _.

(** The Iris instance for the language of the machine. The invariants are
    the invariants of the logic ([cpp_has_inv]). Thus, the fancy update of
    [mpred] is the fancy update of the weakest precondition. *)
#[global] Instance opsem_irisGS `{!cpp_logic thread_info Σ} {σ : genv} {MM : MachineMem}
    {SI : StateInterp σ} : irisGS (cpp_lang σ) Σ :=
{ iris_invGS := cpp_has_inv
; state_interp m _ _ _ := mem_interp m
; fork_post _ := True%I
; num_laters_per_step _ := 0
; state_interp_mono _ _ _ _ := fupd_intro _ _ }.
