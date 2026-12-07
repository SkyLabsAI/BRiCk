(*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)

(** * Soundness of the derived computations of BRiCk

BRiCk defines [interp] (the destruction of temporaries), [wp_discard] and
[wp_initialize] from the weakest preconditions. The machine has a focus for
each of them. The lemmas of this file connect the two. *)

Require Import skylabs.iris.extra.proofmode.proofmode.

Require Import skylabs.lang.cpp.logic.
Require Import skylabs.lang.cpp.model.opsem.sound_base.

#[local] Set Printing Coercions.

Section with_cpp.
  Context {thread_info : biIndex} {Σ : gFunctors} {CL : cpp_logic thread_info Σ}.
  Context {σ : genv} {MM : MachineMem} {SI : StateInterp σ}.
  Context {MD : MachineDet} {OM : OperatorMono} {WM : WpModel}.

  #[local] Set Default Proof Using "WM".

  (** The destruction of temporaries ([interp] and [Ffree]). *)
  Lemma interp_sound tu tu' free Q K Φ :
    sub_module tu tu' ->
    denoteModule tu' -∗ interp tu free Q -∗
    (Q -∗ WPm (Fret Rdone, K) Φ) -∗
    WPm (Ffree tu' free, K) Φ.
  Proof.
  Admitted.

  (** The evaluation of a discarded expression ([wp_discard] and
      [Fdiscard]). *)
  Lemma discard_sound tu tu' ρ e Q K Φ :
    sub_module tu tu' ->
    denoteModule tu' -∗ wp_discard tu ρ e Q -∗
    (∀ free, Q free -∗ WPm (Fret (Rtemps free), K) Φ) -∗
    WPm (Fdiscard tu' ρ e, K) Φ.
  Proof.
  Admitted.

  (** The initialization of an object ([wp_initialize] and [Finitialize]).
      The machine allocates the object before the initialization. Thus, the
      lemma takes the ownership of the uninitialized object. *)
  Lemma initialize_sound tu tu' ρ qty p e Q K Φ :
    sub_module tu tu' ->
    denoteModule tu' -∗ wp_initialize tu ρ qty p e Q -∗
    (∀ ty c, [| scalar_type qty = Some (ty, c) |] -∗ tptsto ty (cQp.mut 1) p Vundef) -∗
    (∀ free, Q free -∗ WPm (Fret (Rtemps free), K) Φ) -∗
    WPm (Finitialize tu' ρ qty p e, K) Φ.
  Proof.
  Admitted.
End with_cpp.
