(*
 * Copyright (C) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)
(** Bit-fields: values and ownership. The definitions are in
    [heap_pred/bitfield.v], because the ownership of a class ([struct_defR])
    includes the ownership of its bit-fields. *)
Require Export skylabs.lang.cpp.logic.heap_pred.bitfield.
