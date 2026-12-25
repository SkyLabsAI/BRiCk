(* Copyright (c) 2026 SkyLabs AI, Inc.
   This software is distributed under the terms of the BedRock Open-Source License.
   See the LICENSE-BedRock file in the repository root for details. *)

(* Claude (an AI model of Anthropic) wrote this file.

   The translation unit [Tu.unit_tu] (the extracted value of the Rocq term
   of a translation unit) in the OCaml Marshal format, for opsem_runner.
   The value has the same representation as [Runner_x.translation_unit],
   because Rocq extracts the two from the same definitions with the same
   options. *)

let () =
  set_binary_mode_out stdout true;
  Marshal.to_channel stdout Tu.unit_tu []
