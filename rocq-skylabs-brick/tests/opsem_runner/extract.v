(*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)

(** The extraction of the runner of [model/opsem/exec/run.v] to OCaml.
    Claude (an AI model of Anthropic) wrote this file. *)

Require Import skylabs.lang.cpp.model.inductive_pointers.
Require Import skylabs.lang.cpp.model.opsem.exec.prim.
Require Import skylabs.lang.cpp.model.opsem.exec.mem.
Require Import skylabs.lang.cpp.model.opsem.exec.step.
Require Import skylabs.lang.cpp.model.opsem.exec.run.

Require Extraction.
From Stdlib Require Import ExtrOcamlBasic ExtrOcamlNatBigInt ExtrOcamlZBigInt ExtrOCamlInt63
  ExtrOCamlPString.

Extraction Language OCaml.
Set Warnings "-extraction-reserved-identifier,-extraction-opaque-accessed,-extraction-default-directory".

(** The parameters without a definition that the runner computes with, and
    the address of a global variable, for which the runner has its own
    function. The OCaml module [Hooks] has a reference for each of them; [opsem_runner.ml]
    sets the references. *)
Extract Constant types.align_of =>
  "(fun s t -> Obj.magic (!Hooks.align_of (Obj.repr s) (Obj.repr t)))".
Extract Constant simple_pointers_utils.global_ptr_encode_vaddr.body =>
  "(fun o -> Obj.magic (!Hooks.encode_vaddr (Obj.repr o)))".

(** The raw bytes. BRiCk declares the type [raw_byte] without a definition.
    Here it is the type [xbyte] of [exec/prim.v]: an indeterminate byte, an
    integer, a byte of a pointer, or a padding byte. [Hooks.raw_byte] has the type [Obj.t],
    because its OCaml code comes before the code of [xbyte];
    [opsem_runner.ml] gives the conversions and the equality. *)
Extract Constant values.VALUES_INTF_AXIOM.raw_byte => "Hooks.raw_byte".
Extract Constant values.VALUES_INTF_AXIOM.raw_byte_eq_dec =>
  "(fun a b -> !Hooks.raw_byte_eq a b)".

Extraction "runner_x.ml" startup run_entry ch_seed ch_along rs_set_ch xbyte_eq_dec x_align_of anon_addr.
