(*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)

(** * The hypotheses of the model

The soundness lemmas of this directory ([*_sound.v]) hold in sections with
typeclass hypotheses. The module type [OPSEM_MODEL] packages these
hypotheses. The functors [ExprModel] ([expr_model.v]) and [StmtModel]
([stmt_model.v]) take a module of this type.

The instances are [#[export]]. A file that only requires this file does not
get them. A functor that takes [M : OPSEM_MODEL] gets them with [Import M]. *)

Require Import skylabs.lang.cpp.logic.
Require Import skylabs.lang.cpp.model.opsem.machine.
Require Import skylabs.lang.cpp.model.opsem.state_interp.
Require Import skylabs.lang.cpp.model.opsem.wp_model.

Module Type OPSEM_MODEL.
  #[export] Declare Instance MM : MachineMem.
  #[export] Declare Instance MD : MachineDet.
  #[export] Declare Instance OM : OperatorMono.
  #[export] Declare Instance OP : OperatorPtr.
  #[export] Declare Instance SI :
    forall {thread_info : biIndex} {Σ : gFunctors} {CL : cpp_logic thread_info Σ}
      (σ : genv), StateInterp σ.
  #[export] Declare Instance WM :
    forall {thread_info : biIndex} {Σ : gFunctors} {CL : cpp_logic thread_info Σ}
      (σ : genv), WpModel (σ:=σ).
End OPSEM_MODEL.
