(*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)

(** * The program logic over the weakest preconditions, as one module

The files [const.v], [builtins.v], [cptr.v], [destroy.v], [initializers.v],
[call.v] and [func.v] have module types with parameters for the weakest
preconditions ([WPE_SIG] of [wp.v]), and make no instance. A definition that
does not use the weakest preconditions is at the top level of its file.

[WP_LOGIC] is the bundle of them: a module type with one submodule for each
file. A module type or a functor that uses these files takes the weakest
preconditions and one module of type [WP_LOGIC] (for example [Expr] in
[expr.v]).

An instance of [WP_LOGIC] defines the submodules in itself. Thus each
definition has one name. A bundle that is made from instances that exist
(with [Module destroy := ...]) has aliases of them; do not make one.

The instance for BRiCk is the module [WPL] at the end of this file. *)
Require Export skylabs.lang.cpp.logic.wp.
Require Export skylabs.lang.cpp.logic.const.
Require Export skylabs.lang.cpp.logic.builtins.
Require Export skylabs.lang.cpp.logic.cptr.
Require Export skylabs.lang.cpp.logic.destroy.
Require Export skylabs.lang.cpp.logic.initializers.
Require Export skylabs.lang.cpp.logic.call.
Require Export skylabs.lang.cpp.logic.func.

Module Type WP_LOGIC (WPE : WPE_SIG).
  Module Export const.
    Include CONST_SIG.
  End const.
  Module Export builtins.
    Include BUILTINS_SIG.
  End builtins.
  Module Export cptr.
    Include CPTR_F WPE.
  End cptr.
  Module Export destroy.
    Include DESTROY_F WPE const.
  End destroy.
  Module Export initializers.
    Include INITIALIZERS_F WPE const destroy.
  End initializers.
  Module Export call.
    Include CALL_F WPE const destroy initializers.
  End call.
  Module Export func.
    Include FUNC_F WPE const builtins destroy initializers.
  End func.
End WP_LOGIC.

(** The instance for BRiCk. [Include] of a module type declares its
    parameters and axioms, and defines the rest. *)
Module Export WPL <: WP_LOGIC WPE.
  Include WP_LOGIC WPE.
End WPL.
