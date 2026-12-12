(*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)

(** * The program logic of BRiCk at the model

The files of [logic/] that use the weakest preconditions have module types
with parameters for the signature [WPE_SIG] ([logic/wp.v]). Each file makes
the instance of BRiCk, for the abstract module [WPE]. This file makes the
instances for the model.

- [OPSEM_ENV Mem] is the interface that the soundness proofs ([*_sound.v])
  use, for a memory of the machine ([Mem : OPSEM_MEM]). It is one module with
  three parts: an instance of the program logic ([OPSEM_LOGIC]), the class
  [WpModel], which states that the weakest preconditions of this instance
  are the definitions of [wp_model.v], and the declared modules
  ([OPSEM_RULES], see below). Thus a functor over the model takes the memory
  and one parameter for all of them. In [OPSEM_ENV], the weakest
  preconditions are opaque. Thus the proofs do not unfold them by accident.
- [OpsemEnv] is the implementation of [OPSEM_ENV] for a memory of the
  machine. The weakest preconditions are the modules of [wpe_model.v]. The
  instance of [WpModel] is by reflexivity.

** The declared modules

[OpsemEnv] declares these modules for the model ([Declare Module]).

- [E] and [S] have the definitions of [logic/expr.v] and [logic/stmt.v]
  ([EXPR_DEFS], [STMT_DEFS]), and no rule. [S] also has the parameter
  [static_initialized] and its instances. The model has no definition for
  it.
- [E_rules], [S_rules] and [E__typeid] have only rules, as axioms. Their
  only function is to give the statements: the soundness lemma [X] has
  the type of the axiom [X] of one of these modules. The soundness files do
  not import these modules. Thus the short name [X] is the soundness lemma,
  and a proof cannot use the axiom by its short name. The rules of
  [compile.v] ([COMPILE_SIG]) have no declared module: the soundness lemmas
  of [func_sound.v], [mcall_sound.v] and [ctor_sound.v] state them in
  full.
- [atomics], [E__newdelete] and [E__bitfield] have definitions and rules in
  one module type. The soundness files import them for the definitions and
  for the parameter [wp_atom] of [logic/atomics.v] (see [WpAtomModel] in
  [atomic_sound.v]). TODO: split these module types as [Expr] and [Stmt].

The laws of [StateInterp] mention [type_infoR] and [new_token]. These are
not in a module type: BRiCk declares them one time ([logic/typeid.v],
[logic/new_delete.v]), thus the rules of [E__typeid] and [E__newdelete]
here mention the same ones.

The module [sound] of the functor [OpsemModel] ([sound_all.v]) is the sum
of the soundness files. Each soundness lemma has the name of its axiom.
The checks [<:] of [sound] show that the model has the rules of
[EXPR_RULES], [STMT_RULES], [COMPILE_SIG] and [Expr__typeid]. Rocq does not
check that a soundness proof uses no declared rule; the command
[Print Assumptions] on the lemmas of [sound] does.

TODO: there is no such check for [Expr__bitfield], [Expr__newdelete] and
[ATOMICS_SIG]. Each of these module types has definitions and rules in one
module type. For example, [Expr__newdelete] has sealed definitions that use
the weakest preconditions ([wp_delete_obj], [wp_invoke_delete], ...). A
module of that type must have the same definitions as [E__newdelete] here,
thus copies or aliases of them. Split these module types first. For
[ATOMICS_SIG], see also [WpAtomModel]. *)

Require Import skylabs.iris.extra.proofmode.proofmode.
Require Import skylabs.lang.cpp.logic.
Require Import skylabs.lang.cpp.logic.builtins.
Require Import skylabs.lang.cpp.logic.atomics.
Require Import skylabs.lang.cpp.logic.typeid.
Require Import skylabs.lang.cpp.logic.new_delete.
Require Import skylabs.lang.cpp.logic.expr_bitfield.
Require Import skylabs.lang.cpp.model.opsem.machine.
Require Import skylabs.lang.cpp.model.opsem.state_interp.
Require Import skylabs.lang.cpp.model.opsem.wp_model.
Require Export skylabs.lang.cpp.model.opsem.wpe_model.

(** The program logic for a memory of the machine, as one module: the memory,
    the weakest preconditions, and one submodule for each file of the
    program logic over them. *)
Module Type OPSEM_LOGIC.
  Declare Module WPE : WPE_SIG.
  Declare Module const : CONST_SIG.
  Declare Module builtins : BUILTINS_SIG.
  Declare Module cptr : CPTR_F WPE.
  Declare Module destroy : DESTROY_F WPE const.
  Declare Module initializers : INITIALIZERS_F WPE const destroy.
  Declare Module call : CALL_F WPE const destroy initializers.
  Declare Module func : FUNC_F WPE const builtins destroy initializers.
End OPSEM_LOGIC.

(** The class [WpModel]: the weakest preconditions of [logic/wp.v],
    [logic/const.v] and [logic/builtins.v] in a program logic [L] are the
    definitions of [wp_model.v]. *)
Module Type WP_MODEL_F (Import Mem : OPSEM_MEM) (Import L : OPSEM_LOGIC).
  Import L.WPE L.const L.builtins.

  Class WpModel `{!cpp_logic thread_info Σ} {σ : genv} : Prop :=
  { wp_operand_unseal : @wp_operand _ _ _ σ = wp_operand_m
  ; wp_lval_unseal : @wp_lval _ _ _ σ = wp_lval_m
  ; wp_xval_unseal : @wp_xval _ _ _ σ = wp_xval_m
  ; wp_bitfield_glval_unseal : @wp_bitfield_glval _ _ _ σ = wp_bitfield_glval_m
  ; wp_init_unseal : @wp_init _ _ _ σ = wp_init_m
  ; wp_unseal : @wp _ _ _ σ = wp_m
  ; wp_fptr_unseal : @wp_fptr _ _ _ σ = wp_fptr_m
  ; wp_const_unseal : (fun tu => @wp_const _ _ _ tu σ) = wp_const_m
  ; wp_builtin_unseal : @wp_builtin _ _ _ σ = wp_builtin_m }.
End WP_MODEL_F.

Module Type WP_MODEL_T (Mem : OPSEM_MEM) (L : OPSEM_LOGIC).
  Include WP_MODEL_F Mem L.

  #[export] Declare Instance WM :
    forall {thread_info : biIndex} {Σ : gFunctors} {CL : cpp_logic thread_info Σ}
      (σ : genv), WpModel (σ:=σ).
End WP_MODEL_T.

(** The modules of BRiCk that the soundness proofs need, for a program logic
    [L]. [E] and [S] have only the definitions of [logic/expr.v] and
    [logic/stmt.v], not the rules. The other three modules also have rules as
    axioms. *)
Module Type OPSEM_RULES (Import L : OPSEM_LOGIC).
  Declare Module atomics : ATOMICS_SIG WPE.
  Declare Module E : EXPR_DEFS WPE const destroy initializers call.
  Declare Module S : STMT_DEFS WPE const destroy initializers.
  Declare Module E__newdelete : Expr__newdelete WPE const destroy initializers call.
  Declare Module E__bitfield : Expr__bitfield WPE const destroy initializers call E.

  (** The rules that have no definitions. The soundness lemma [X] takes
      its statement from the axiom [X] of these modules. Do not import them:
      a proof must not use them. *)
  Declare Module E_rules : EXPR_RULES WPE const destroy initializers call E.
  Declare Module S_rules : STMT_RULES WPE const destroy initializers S.
  Declare Module E__typeid : Expr__typeid WPE.
End OPSEM_RULES.

Module Type OPSEM_ENV (Mem : OPSEM_MEM) := OPSEM_LOGIC <+ WP_MODEL_T Mem <+ OPSEM_RULES.

Module OpsemEnv (Import Mem : OPSEM_MEM) <: OPSEM_ENV Mem.
  Module WPE := WpeModel Mem.
  Module const := ConstModel Mem.
  Module builtins := BuiltinsModel Mem.
  Module cptr. Include CPTR_F WPE. End cptr.
  Module destroy. Include DESTROY_F WPE const. End destroy.
  Module initializers. Include INITIALIZERS_F WPE const destroy. End initializers.
  Module call. Include CALL_F WPE const destroy initializers. End call.
  Module func. Include FUNC_F WPE const builtins destroy initializers. End func.

  Include WP_MODEL_F Mem.

  #[export] Instance WM {thread_info : biIndex} {Σ : gFunctors}
    {CL : cpp_logic thread_info Σ} (σ : genv) : WpModel (σ:=σ).
  Proof. by split. Qed.

  (** The declared modules. *)
  Include OPSEM_RULES.
End OpsemEnv.
