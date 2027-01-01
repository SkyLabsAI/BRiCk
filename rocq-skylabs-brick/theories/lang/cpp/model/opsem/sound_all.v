(*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)

(** * The model of the rules of BRiCk

Each file [X_sound.v] is a module type [X_sound_F] over a memory of the
machine ([Mem : OPSEM_MEM]), an instance of the program logic
([Env : OPSEM_ENV Mem]) and the files that it uses. A soundness lemma has
the name of the axiom of BRiCk that it proves, and the statement of that
axiom ([RULE (@E_rules.X)]).

For a memory [Mem], the functor [OpsemModel] makes the program logic at the
model ([Env := OpsemEnv Mem], see [opsem_env.v]) and the module [sound],
the sum of all files. An [Include] of a file gives the module [sound] for
each file that the file uses. Thus all files and adequacy are about one
instance [Env].

The checks [<:] of [sound] are the proof that the model has the rules of
five module types of BRiCk: [EXPR_RULES] ([logic/expr.v]), [STMT_RULES]
([logic/stmt.v]), [COMPILE_SIG] ([compile.v]), [Expr__typeid]
([logic/typeid.v]) and [ASM_SIG] ([logic/asm.v]). Rocq checks that each axiom of these module types has a
lemma in [sound] with a convertible statement. The derived rules of
[EXPR_RULES] and [STMT_RULES] are in [derived_sound.v]. Rocq does not check
that a soundness proof uses no declared rule of [Env]; the command
[Print Assumptions] on the lemmas of [sound] does.

These soundness lemmas are admitted (see the [TODO(discrepancy)] comments):
- in [call_sound.v]: [wp_operand_call];
- in [expr_cast_sound.v]: [wp_operand_cast_null], [wp_operand_cast_null_int],
  [wp_operand_implicit_init], [wp_operand_cast_derived2base],
  [wp_operand_cast_base2derived], [wp_operand_cast_null2memberptr];
- in [mcall_sound.v]: [wp_operand_this], [wp_operand_member_call],
  [wp_operand_operator_call], [wp_operand_member_call_dtor_complete];
- in [rtti_sound.v]: [wp_operand_cast_dynamic_ptr],
  [wp_operand_cast_dynamic_void], [wp_lval_cast_dynamic_ref],
  [wp_xval_cast_dynamic_ref];
- in [unsupported_sound.v]: [end_provides_storage], an axiom about memory
  that is out of the scope of the model.
The lemma [reference_to_has_type_ref] of [ref_sound.v] is also admitted.

All files are about the incomplete machine ([incomplete_machine] in
[machine.v], [complete = false]): it loops at each gap ([Agap]). The
complete machine has no soundness proof.

The machine does not model classes with virtual bases ([Gvstruct]). It
loops on their construction and destruction, on conversions to a virtual
base ([Cderived2vbase]), on virtual calls whose object expression is a
conversion to a virtual base ([receiver_shape_of]) or whose final overrider
only [vdispatch] finds, and on <<dynamic_cast>> results that are not at a
static offset. Thus the rules for these cases hold in the model only
because the machine loops.
Some soundness lemmas use it, for example the rules of [STMT_RULES] that
bind a reference.

Three module types of rules have no check [<:]: [Expr__bitfield]
([logic/expr_bitfield.v]), [Expr__newdelete] ([logic/new_delete.v]) and
[ATOMICS_SIG] ([logic/atomics.v]). Each one has definitions and rules in
one module type. A module of such a type must have the same definitions as
the declared module of [Env] ([Env.E__bitfield], [Env.E__newdelete],
[Env.atomics]), thus copies or aliases of them. The soundness lemmas of
their rules ([bitfield_sound.v], [new_delete_sound.v],
[unsupported_sound.v], [atomic_sound.v]) also have the names of the axioms,
but only [Print Assumptions] checks them. See the TODO in [opsem_env.v]. *)

Require Import skylabs.lang.cpp.logic.
Require Import skylabs.lang.cpp.compile.
Require Import skylabs.lang.cpp.model.opsem.opsem_env.
Require Import skylabs.lang.cpp.model.opsem.aux_sound.
Require Import skylabs.lang.cpp.model.opsem.array_sound.
Require Import skylabs.lang.cpp.model.opsem.asm_sound.
Require Import skylabs.lang.cpp.model.opsem.expr_binop_sound.
Require Import skylabs.lang.cpp.model.opsem.atomic_sound.
Require Import skylabs.lang.cpp.model.opsem.expr_agg_sound.
Require Import skylabs.lang.cpp.model.opsem.bitfield_sound.
Require Import skylabs.lang.cpp.model.opsem.ref_sound.
Require Import skylabs.lang.cpp.model.opsem.call_sound.
Require Import skylabs.lang.cpp.model.opsem.func_sound.
Require Import skylabs.lang.cpp.model.opsem.subobj_sound.
Require Import skylabs.lang.cpp.model.opsem.ctor_sound.
Require Import skylabs.lang.cpp.model.opsem.virt_sound.
Require Import skylabs.lang.cpp.model.opsem.class_call_sound.
Require Import skylabs.lang.cpp.model.opsem.expr_cast_sound.
Require Import skylabs.lang.cpp.model.opsem.expr_lval_sound.
Require Import skylabs.lang.cpp.model.opsem.expr_misc_sound.
Require Import skylabs.lang.cpp.model.opsem.expr_sound.
Require Import skylabs.lang.cpp.model.opsem.init_sound.
Require Import skylabs.lang.cpp.model.opsem.mcall_sound.
Require Import skylabs.lang.cpp.model.opsem.new_delete_sound.
Require Import skylabs.lang.cpp.model.opsem.rtti_sound.
Require Import skylabs.lang.cpp.model.opsem.stmt_sound.
Require Import skylabs.lang.cpp.model.opsem.stmt_switch_sound.
Require Import skylabs.lang.cpp.model.opsem.unsupported_sound.
Require Import skylabs.lang.cpp.model.opsem.derived_sound.
Require Import skylabs.lang.cpp.model.opsem.adequacy.

Module OpsemModel (Mem : OPSEM_MEM).
  Module Env := OpsemEnv Mem.
  Module Export sound
      <: EXPR_RULES Env.WPE Env.const Env.destroy Env.initializers Env.call Env.E
      <: STMT_RULES Env.WPE Env.const Env.destroy Env.initializers Env.S
      <: COMPILE_SIG Env.WPE Env.const Env.builtins Env.destroy Env.initializers Env.func
      <: Expr__typeid Env.WPE
      <: ASM_SIG Env.WPE Env.const Env.destroy.
    Include aux_sound_F Mem Env.
    Include array_sound_F Mem Env.
    Include asm_sound_F Mem Env.
    Include ref_sound_F Mem Env.
    Include call_sound_F Mem Env.
    Include expr_binop_sound_F Mem Env.
    Include atomic_sound_F Mem Env.
    Include expr_agg_sound_F Mem Env.
    Include bitfield_sound_F Mem Env.
    Include func_sound_F Mem Env.
    Include subobj_sound_F Mem Env.
    Include ctor_sound_F Mem Env.
    Include virt_sound_F Mem Env.
    Include class_call_sound_F Mem Env.
    Include expr_cast_sound_F Mem Env.
    Include expr_lval_sound_F Mem Env.
    Include expr_misc_sound_F Mem Env.
    Include expr_sound_F Mem Env.
    Include init_sound_F Mem Env.
    Include mcall_sound_F Mem Env.
    Include new_delete_sound_F Mem Env.
    Include rtti_sound_F Mem Env.
    Include stmt_sound_F Mem Env.
    Include stmt_switch_sound_F Mem Env.
    Include derived_sound_F Mem Env.
    Include unsupported_sound_F Mem Env.
    Include adequacy_F Mem Env.
  End sound.
End OpsemModel.
