(*
 * Copyright (C) 2022 BlueRock Security, Inc.
 *
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)

(**
 * This file declares some Dbs for our developments.
 *)

(* [sl_opacity] is a database for marking definitions opaque.
   It is intended to be extended by users of [Hint Opaque] entries.
 *)
Create HintDb sl_opacity discriminated.

(* Typeclass search that needs more nested instances than this is most likely
   a loop between instances: report it as an error with the goals on the
   offending branch, instead of backtracking into other instances. This is a
   loop guard: hints should not walk program ASTs, so that search depth does
   not grow with input programs, while walks over specs or over the proof-mode
   context, which can get deep (119 measured), stay well below it.
   [#[global]] since most files only [Require] this one, e.g. via
   [skylabs.prelude.base]. *)
#[global] Set Typeclasses Fatal Depth 256.

Create HintDb pure discriminated.
