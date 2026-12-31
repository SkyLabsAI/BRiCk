(* Copyright (c) 2026 SkyLabs AI, Inc.
   This software is distributed under the terms of the BedRock Open-Source License.
   See the LICENSE-BedRock file in the repository root for details. *)

(* Claude (an AI model of Anthropic) wrote this file.

   The function [align_of], which Rocq declares without a definition, and
   [global_ptr_encode_vaddr], whose definition the runner replaces with its
   own addresses. The extracted code calls them through these references, because their OCaml code uses
   functions that come later in the extracted file. [opsem_runner.ml] sets
   the references. *)

let align_of : (Obj.t -> Obj.t -> Obj.t) ref =
  ref (fun _ _ -> failwith "Hooks.align_of is not set")

let encode_vaddr : (Obj.t -> Obj.t) ref =
  ref (fun _ -> failwith "Hooks.encode_vaddr is not set")

(* The type of the raw bytes of the extracted code: the type [xbyte], which
   comes later in the extracted file. *)
type raw_byte = Obj.t

let raw_byte_eq : (raw_byte -> raw_byte -> bool) ref =
  ref (fun _ _ -> failwith "Hooks.raw_byte_eq is not set")
