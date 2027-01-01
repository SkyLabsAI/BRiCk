(*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)

(** * The model implements the signatures of the weakest preconditions

The module type [OPSEM_MEM] has the memory of the machine and its laws. For
each module of this type:

- [WpeModel] implements [WPE_SIG] ([logic/wp.v]): the weakest preconditions
  of BRiCk are the definitions of [wp_model.v] (the weakest precondition of
  the machine).
- [ConstModel] implements [CONST_SIG] ([logic/const.v]).
- [BuiltinsModel] implements [BUILTINS_SIG] ([logic/builtins.v]). The model
  of [wp_builtin] is [True]: the machine does not run builtin functions, it
  loops on them.

Each module defines the parameters of the base module type ([WPE_BASE],
[CONST_BASE], [BUILTINS_BASE]) and proves its axioms. Then it includes the
derived module type ([WPE_DERIVED], [CONST_DERIVED], [BUILTINS_DERIVED]).

A definition without a type proves an axiom when its type is convertible
with the statement of the axiom. The lemmas of [wp_model.v] and
[const_model.v] have the statements of the axioms, with the model in the
place of the weakest preconditions. Rocq checks each functor against its
module type. Thus the statements are the ones of BRiCk. *)

Require Import skylabs.prelude.base.
Require Import skylabs.iris.extra.proofmode.proofmode.
Require Import skylabs.iris.extra.bi.ChargeCompat.
Require Import skylabs.iris.extra.bi.errors.
Require Import skylabs.lang.cpp.syntax.
Require Import skylabs.lang.cpp.semantics.
Require Import skylabs.prelude.arith.builtins.
Require Import skylabs.lang.cpp.logic.pred.
Require Import skylabs.lang.cpp.logic.path_pred.
Require Import skylabs.lang.cpp.logic.heap_pred.
Require Import skylabs.lang.cpp.logic.wp.
Require Import skylabs.lang.cpp.logic.const.
Require Import skylabs.lang.cpp.logic.builtins.
Require Import skylabs.lang.cpp.model.opsem.machine.
Require Import skylabs.lang.cpp.model.opsem.state_interp.
Require Import skylabs.lang.cpp.model.opsem.wp_model.
Require Import skylabs.lang.cpp.model.opsem.const_model.

#[local] Set Primitive Projections.

(** The memory of the machine and its laws. *)
Module Type OPSEM_MEM.
  #[export] Declare Instance MM : MachineMem.
  #[export] Declare Instance MD : MachineDet.
  #[export] Declare Instance OM : OperatorMono.
  #[export] Declare Instance OP : OperatorPtr.
  #[export] Declare Instance SI :
    forall {thread_info : biIndex} {Σ : gFunctors} {CL : cpp_logic thread_info Σ}
      (σ : genv), StateInterp σ.
End OPSEM_MEM.

Module WpeModel (Import Mem : OPSEM_MEM) <: WPE_SIG.
Section with_cpp.
  Context `{Σ : cpp_logic}.

  Definition wp_lval {resolve : genv} := wp_lval_m (σ:=resolve).
  Definition wp_lval_shift {σ : genv} := wp_glval_m_shift (σ:=σ) VCl.
  Definition wp_lval_well_typed {σ : genv} := wp_glval_m_well_typed (σ:=σ) VCl.
  Definition wp_lval_models {σ : genv} := wp_glval_m_models (σ:=σ) VCl.
  Definition wp_lval_frame σ := wp_glval_m_frame (σ:=σ) VCl.
  Definition wp_lval_ne {σ : genv} := wp_glval_m_ne (σ:=σ) VCl.
  #[global] Existing Instance wp_lval_ne.

  Definition wp_bitfield_glval {resolve : genv} := wp_bitfield_glval_m (σ:=resolve).
  Definition wp_bitfield_glval_shift {σ : genv} := wp_bitfield_glval_m_shift (σ:=σ).
  Definition wp_bitfield_glval_models {σ : genv} := wp_bitfield_glval_m_models (σ:=σ).
  Definition wp_bitfield_glval_frame σ := wp_bitfield_glval_m_frame (σ:=σ).
  Definition wp_bitfield_glval_ne {σ : genv} := wp_bitfield_glval_m_ne (σ:=σ).
  #[global] Existing Instance wp_bitfield_glval_ne.

  Definition wp_init {resolve : genv} := wp_init_m (σ:=resolve).
  Definition wp_init_shift {σ : genv} := wp_init_m_shift (σ:=σ).
  Definition wp_init_models {σ : genv} tu ty ρ := wp_init_m_models (σ:=σ) tu ρ ty.
  Definition wp_init_well_typed {σ : genv} tu ty ρ := wp_init_m_well_typed (σ:=σ) tu ρ ty.
  Definition wp_init_frame σ := wp_init_m_frame (σ:=σ).
  Definition wp_init_type_equiv σ := wp_init_m_type_equiv (σ:=σ).
  Definition wp_init_ne {σ : genv} := wp_init_m_ne (σ:=σ).
  #[global] Existing Instance wp_init_ne.

  Definition wp_operand {resolve : genv} := wp_operand_m (σ:=resolve).
  Definition wp_operand_shift {σ : genv} := wp_operand_m_shift (σ:=σ).
  Definition wp_operand_models {σ : genv} := wp_operand_m_models (σ:=σ).
  Definition wp_operand_frame σ := wp_operand_m_frame (σ:=σ).
  Definition wp_operand_well_typed {σ : genv} := wp_operand_m_well_typed (σ:=σ).
  Definition wp_operand_ne {σ : genv} := wp_operand_m_ne (σ:=σ).
  #[global] Existing Instance wp_operand_ne.

  Definition wp_xval {resolve : genv} := wp_xval_m (σ:=resolve).
  Definition wp_xval_well_typed {σ : genv} := wp_glval_m_well_typed (σ:=σ) VCx.
  Definition wp_xval_shift {σ : genv} := wp_glval_m_shift (σ:=σ) VCx.
  Definition wp_xval_models {σ : genv} := wp_glval_m_models (σ:=σ) VCx.
  Definition wp_xval_frame σ := wp_glval_m_frame (σ:=σ) VCx.
  Definition wp_xval_ne {σ : genv} := wp_glval_m_ne (σ:=σ) VCx.
  #[global] Existing Instance wp_xval_ne.

  Definition wp {resolve : genv} := wp_m (σ:=resolve).
  Definition wp_ne σ := wp_m_ne (σ:=σ).
  #[global] Existing Instance wp_ne.
  Definition wp_shift σ := wp_m_shift (σ:=σ).
  Definition wp_models σ := wp_m_models (σ:=σ).
  Definition wp_frame {σ : genv} := wp_m_frame (σ:=σ).

  Definition wp_fptr {σ : genv} := wp_fptr_m (σ:=σ).
  Definition wp_fptr_ne {σ : genv} := wp_fptr_m_ne (σ:=σ).
  #[global] Existing Instance wp_fptr_ne.
  Definition wp_fptr_complete_type {σ : genv} := wp_fptr_m_complete_type (σ:=σ).
  Definition wp_fptr_frame_fupd {σ : genv} := wp_fptr_m_frame_fupd (σ:=σ).
  Definition wp_fptr_fupd {σ : genv} := wp_fptr_m_fupd (σ:=σ).
  Definition fupd_spec {σ : genv} := wp_fptr_m_fupd_spec (σ:=σ).
End with_cpp.

  Include WPE_DERIVED.
End WpeModel.

Module ConstModel (Import Mem : OPSEM_MEM) <: CONST_SIG.
Section defs.
  Context `{Σ : cpp_logic}.

  Definition wp_const tu {σ : genv} := wp_const_m (σ:=σ) tu.
  Definition wp_const_frame {σ : genv} := wp_const_m_frame (σ:=σ).
  Definition wp_const_shift {σ : genv} := wp_const_m_shift (σ:=σ).
  Definition wp_const_intro {σ : genv} := wp_const_m_intro (σ:=σ).
  Definition wp_const_atomic_intro {σ : genv} := wp_const_m_atomic_intro (σ:=σ).
End defs.

  Include CONST_DERIVED.
End ConstModel.

Module BuiltinsModel (Import Mem : OPSEM_MEM) <: BUILTINS_SIG.
Definition wp_builtin `{Σ : cpp_logic, σ : genv} := wp_builtin_m.

Section wp_builtin.
  Context `{Σ : cpp_logic}.

  Definition wp_builtin_frame (σ : genv) := wp_builtin_m_frame.
  Definition wp_builtin_shift (σ : genv) := wp_builtin_m_shift.
End wp_builtin.

Section wp_builtin.
  Context `{Σ : cpp_logic, σ : genv}.

  (** The model of [wp_builtin] is [True] ([wp_builtin_m_intro]). Thus each
      axiom about one builtin function holds. *)
  #[local] Notation Tfunction ret args :=
    (Tfunction $ FunctionType ret args).

  Lemma wp_expect : forall exp c Q,
      Q exp |-- wp_builtin "__builtin_expect" (Tfunction Tlong (Tlong :: Tlong :: nil)) (exp :: c :: nil) Q.
  Proof. intros. exact: wp_builtin_m_intro. Qed.

  Lemma wp_move : forall ret_ty arg_ty arg Q,
    trv_ref QM (drop_reference arg_ty) = ret_ty ->
        Q arg
    |-- wp_builtin "move" (Tfunction ret_ty [arg_ty]) (arg :: nil) Q.
  Proof. intros. exact: wp_builtin_m_intro. Qed.

  Lemma wp_forward : forall ret_ty arg_ty arg Q,
    trv_ref QM (drop_reference ret_ty) = arg_ty \/ tref QM (drop_reference ret_ty) = arg_ty ->
        Q arg
    |-- wp_builtin "forward" (Tfunction ret_ty [arg_ty]) (arg :: nil) Q.
  Proof. intros. exact: wp_builtin_m_intro. Qed.

  Lemma wp_ffs : forall c Q,
          ffs_spec int_rank.Iint c Q
      |-- wp_builtin "__builtin_ffs" (Tfunction Tint (Tint :: nil)) (Vint c :: nil) Q.
  Proof. intros. exact: wp_builtin_m_intro. Qed.

  Lemma wp_ffsl : forall c Q,
          ffs_spec int_rank.Ilong c Q
      |-- wp_builtin "__builtin_ffsl" (Tfunction Tint (Tlong :: nil)) (Vint c :: nil) Q.
  Proof. intros. exact: wp_builtin_m_intro. Qed.

  Lemma wp_ffsll : forall c Q,
          ffs_spec int_rank.Ilonglong c Q
      |-- wp_builtin "__builtin_ffsll" (Tfunction Tint (Tlonglong :: nil)) (Vint c :: nil) Q.
  Proof. intros. exact: wp_builtin_m_intro. Qed.

  Lemma wp_ctz : forall c Q,
          ctz_spec int_rank.Iint c Q
      |-- wp_builtin "__builtin_ctz" (Tfunction Tint (Tuint :: nil)) (Vint c :: nil) Q.
  Proof. intros. exact: wp_builtin_m_intro. Qed.

  Lemma wp_ctzl : forall c Q,
          ctz_spec int_rank.Ilong c Q
      |-- wp_builtin "__builtin_ctzl" (Tfunction Tint (Tulong :: nil)) (Vint c :: nil) Q.
  Proof. intros. exact: wp_builtin_m_intro. Qed.

  Lemma wp_ctzll : forall c Q,
          ctz_spec int_rank.Ilonglong c Q
      |-- wp_builtin "__builtin_ctzll" (Tfunction Tint (Tulonglong :: nil)) (Vint c :: nil) Q.
  Proof. intros. exact: wp_builtin_m_intro. Qed.

  Lemma wp_clz : forall c Q,
          clz_spec int_rank.Iint c Q
      |-- wp_builtin "__builtin_clz" (Tfunction Tint (Tuint :: nil)) (Vint c :: nil) Q.
  Proof. intros. exact: wp_builtin_m_intro. Qed.

  Lemma wp_clzl : forall c Q,
          clz_spec int_rank.Ilong c Q
      |-- wp_builtin "__builtin_clzl" (Tfunction Tint (Tulong :: nil)) (Vint c :: nil) Q.
  Proof. intros. exact: wp_builtin_m_intro. Qed.

  Lemma wp_clzll : forall c Q,
          clz_spec int_rank.Ilonglong c Q
      |-- wp_builtin "__builtin_clzll" (Tfunction Tint (Tulonglong :: nil)) (Vint c :: nil) Q.
  Proof. intros. exact: wp_builtin_m_intro. Qed.

  Lemma wp_bswap16 : forall sz (_ : int_rank.bitsize (genv_abi σ) sz = bitsize.W16) x Q,
          [| has_type_prop (Vint x) $ Tnum sz Unsigned |] ** Q (Vint (bswap bitsize.W16 x))
      |-- wp_builtin "__builtin_bswap16" (Tfunction (Tnum sz Unsigned) (Tnum sz Unsigned :: nil))
          (Vint x :: nil) Q.
  Proof. intros. exact: wp_builtin_m_intro. Qed.

  Lemma wp_bswap32 : forall sz (_ : int_rank.bitsize (genv_abi σ) sz = bitsize.W32) x Q,
          [| has_type_prop (Vint x) $ Tnum sz Unsigned |] ** Q (Vint (bswap bitsize.W32 x))
      |-- wp_builtin "__builtin_bswap32" (Tfunction (Tnum sz Unsigned) (Tnum sz Unsigned :: nil))
          (Vint x :: nil) Q.
  Proof. intros. exact: wp_builtin_m_intro. Qed.

  Lemma wp_bswap64 : forall sz (_ : int_rank.bitsize (genv_abi σ) sz = bitsize.W64) x Q,
          [| has_type_prop (Vint x) (Tnum sz Unsigned) |] ** Q (Vint (bswap bitsize.W64 x))
      |-- wp_builtin "__builtin_bswap64" (Tfunction (Tnum sz Unsigned) (Tnum sz Unsigned :: nil))
          (Vint x :: nil) Q.
  Proof. intros. exact: wp_builtin_m_intro. Qed.

  Lemma wp_bswap128 : forall sz x Q,
      int_rank.bitsize (genv_abi σ) sz = bitsize.W128 ->
          [| has_type_prop (Vint x) (Tnum sz Unsigned) |] ** Q (Vint (bswap bitsize.W128 x))
      |-- wp_builtin "__builtin_bswap128" (Tfunction (Tnum sz Unsigned) (Tnum sz Unsigned :: nil))
        (Vint x :: nil) Q.
  Proof. intros. exact: wp_builtin_m_intro. Qed.

  Lemma wp_launder : forall ty res newp Q,
      provides_storage res newp ty ** (provides_storage res newp ty -* Q (Vptr newp))
      |-- wp_builtin "__builtin_launder" (Tfunction (Tptr Tvoid) (Tptr Tvoid :: nil))
          (Vptr res :: nil) Q.
  Proof. intros. exact: wp_builtin_m_intro. Qed.

  Lemma wp_addressof : forall ty p Q,
      Q (Vptr p)
      |-- wp_builtin "__builtin_addressof" (Tfunction (Tptr ty) (Tref ty :: nil))
          (Vref p :: nil) Q.
  Proof. intros. exact: wp_builtin_m_intro. Qed.

  Lemma wp_is_constant_evaluated : forall Q,
      (Forall b : bool, Q (Vbool b))
      |-- wp_builtin "__builtin_is_constant_evaluated" (Tfunction Tbool nil) nil Q.
  Proof. intros. exact: wp_builtin_m_intro. Qed.
End wp_builtin.

  Include BUILTINS_DERIVED.
End BuiltinsModel.
