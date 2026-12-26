(*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)

(** The extraction of the runner of [model/opsem/exec/run.v] to OCaml.
    Claude (an AI model of Anthropic) wrote this file. *)

Require Import skylabs.lang.cpp.model.inductive_pointers.
Require Import skylabs.lang.cpp.model.opsem.exec.mem.
Require Import skylabs.lang.cpp.model.opsem.exec.run.

Require Extraction.
From Stdlib Require Import ExtrOcamlBasic ExtrOcamlNatBigInt ExtrOcamlZBigInt ExtrOCamlInt63
  ExtrOCamlPString.

Extraction Language OCaml.
Set Warnings "-extraction-reserved-identifier,-extraction-opaque-accessed,-extraction-default-directory".

(** The parameters without a definition that the runner computes with. The
    OCaml module [Hooks] has a reference for each of them; [opsem_runner.ml]
    sets the references. *)
Extract Constant types.align_of =>
  "(fun s t -> Obj.magic (!Hooks.align_of (Obj.repr s) (Obj.repr t)))".
Extract Constant simple_pointers_utils.global_ptr_encode_vaddr =>
  "(fun o -> Obj.magic (!Hooks.encode_vaddr (Obj.repr o)))".

(** The parameters without a definition that the runner does not compute
    with: the type of the raw bytes, and three class instances. The module
    initialization of the extracted code needs a value for each of them.

    The runner has no raw bytes: its memory keeps typed values, and no step
    makes a [Vraw]. So [raw_byte] is the OCaml type [Hooks.raw_byte], which
    has no value, and its equality is the function with no case. A type with
    values and an equality that always answers [true] (the first version of
    this file) would give a wrong answer without an error if a later change
    made the runner compare two raw bytes. *)
Extract Constant values.VALUES_INTF_AXIOM.raw_byte => "Hooks.raw_byte".
Extract Constant values.VALUES_INTF_AXIOM.raw_byte_eq_dec =>
  "(fun (b : Hooks.raw_byte) (_ : Hooks.raw_byte) -> match b with _ -> .)".
Extract Constant PTRS_IMPL.raw_offset_seg_countable =>
  "(Obj.magic ((fun _ -> failwith ""raw_offset_seg_countable""), (fun _ -> failwith ""raw_offset_seg_countable"")) : raw_offset_seg countable)".
Extract Constant PTRS_IMPL.root_ptr_countable =>
  "(Obj.magic ((fun _ -> failwith ""root_ptr_countable""), (fun _ -> failwith ""root_ptr_countable"")) : root_ptr countable)".

Extraction "runner_x.ml" run_unit x_align_of anon_addr.
