(*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)
(** * Link-time checks in the logic

    See [semantics/link_check.v] for the checks. *)
Require Import skylabs.prelude.base.
Require Import skylabs.lang.cpp.syntax.
Require Import skylabs.lang.cpp.semantics.
Require Export skylabs.lang.cpp.semantics.link_check.
Require Import skylabs.lang.cpp.logic.pred.
Require Import skylabs.lang.cpp.logic.translation_unit.

Section with_cpp.
  Context `{Σ : cpp_logic} {σ : genv}.

  (** If the units [tus] pass the link-time checks, except for missing
      definitions, a symbol of one unit that the program defines gets its facts
      from the [denoteModule] of a unit that defines it. *)
  Lemma denoteModule_link_check tus tu n o :
    link_compatible tus = true -> tu ∈ tus -> tu.(symbols) !! n = Some o ->
    program_defines tus n = true ->
    exists tu', tu' ∈ tus /\ defines_symbol tu' n = true /\
      (denoteModule tu' |-- denoteSymbol n o).
  Proof.
    move=> Hok Htu Hn Hp.
    have [tu' [o' [Htu' [Hn' [Hdef Hle]]]]] := link_check_definition tus Hok tu n o Htu Hn Hp.
    exists tu'. split_and!; [done|by rewrite /defines_symbol Hn'|].
    etrans; last exact: denoteSymbol_weaken Hle.
    exact: denoteModule_denoteSymbol Hn'.
  Qed.
End with_cpp.
