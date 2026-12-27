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

Create HintDb pure discriminated.

(* [workv4_hyps] controls the opacity of local hypotheses in the typeclass
   searches that the automation starts. It is here, and not in the automation,
   because the generated translation units add [Hint Opaque] entries to it.
 *)
Create HintDb workv4_hyps discriminated.
#[global] Hint Constants Transparent : workv4_hyps.
