#!/bin/bash
# Usage: assemble.sh SEED... > checks.v
# Writes a Rocq file that checks dyncast_loc against the results of run.sh
# for each SEED (from hSEED.v.part). Each seed adds an
# `Eval vm_compute in (length checksSEED, bad srcSEED checksSEED).`
# Its result is (number of checks, (number of stuck casts, wrong results)).
# The list of wrong results must be empty.
set -e
cd "$(dirname "$0")"
cat <<'HEADER'
Require Import skylabs.lang.cpp.cpp.
Require Import skylabs.lang.cpp.logic.dynamic_cast.
Require Import skylabs.lang.cpp.parser.plugin.cpp2v.

(* [bad tu cs]: the number of checks in [cs] for which [dyncast_loc] is stuck
   ([None]), and the checks for which it gives a result other than the one
   that the compilers agree on. *)
Definition bad (tu : translation_unit) (cs : list (list globname * globname * option (vloc * vloc))) :=
  (length (List.filter (fun '(mdc, t, e) => bool_decide (dyncast_loc tu mdc t = None)) cs),
   List.filter (fun '(mdc, t, e) => negb (bool_decide (dyncast_loc tu mdc t = None \/ dyncast_loc tu mdc t = Some e))) cs).
HEADER
for s in "$@"; do cat "h$s.v.part"; done
