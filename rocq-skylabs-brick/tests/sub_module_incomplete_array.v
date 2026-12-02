(*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)

(** A header may declare an array variable without its major bound
    ([basic.link]: array types of declarations of the same object may differ
    by the presence or absence of a major array bound). [var_type_le] allows
    this in [sub_module]. [cpp.prog] drops each declaration of an incomplete
    array, because another unit can define it with size 0 (see
    [maybe_zero_sized_type]), so units made by [cpp.prog] never contain such
    a declaration. *)

Require Import skylabs.lang.cpp.parser.
Require Import skylabs.lang.cpp.parser.plugin.cpp2v.
Require Import skylabs.lang.cpp.semantics.sub_module.

#[duplicates(error)]
cpp.prog header prog cpp:{{
  extern int a[];
  extern const int ca[];
  extern int m[][2];
  extern int b[3];
}}.

#[duplicates(error)]
cpp.prog source prog cpp:{{
  extern int a[];
  extern const int ca[];
  extern int m[][2];
  extern int b[3];
  int a[3] = {1, 2, 3};
  const int ca[] = {1, 2};
  int m[1][2] = {{1, 2}};
  int b[3];
}}.

Example header_sub_module_source : sub_module header source.
Proof. apply sub_module_mismatch.sound. vm_compute. reflexivity. Qed.

(** Only the declaration with a bound is a symbol of [header]. *)
Example header_drops_incomplete :
  header.(symbols) !! "a"%cpp_name = None /\ header.(symbols) !! "ca"%cpp_name = None /\
  header.(symbols) !! "m"%cpp_name = None /\ is_Some (header.(symbols) !! "b"%cpp_name).
Proof. split; [|split; [|split]]; vm_compute; [reflexivity..| eexists; reflexivity]. Qed.

(** [var_type_le] itself, for units not made by [cpp.prog]. *)
Example var_type_le_incomplete :
  var_type_le (Tincomplete_array Tint) (Tarray Tint 3) = true /\
  var_type_le (Tarray Tint 3) (Tincomplete_array Tint) = false /\
  var_type_le (Tincomplete_array Tint) (Tarray Tint 0) = false.
Proof. split; [|split]; reflexivity. Qed.

(** The relation is directional: a bound in the declaration is not dropped. *)
#[duplicates(error)]
cpp.prog bounded prog cpp:{{
  extern int a[3];
}}.

#[duplicates(error)]
cpp.prog unbounded prog cpp:{{
  extern int a[];
}}.

Eval vm_compute in sub_module_mismatch.compute bounded unbounded.

Example bounded_not_sub_module_unbounded : ~ sub_module bounded unbounded.
Proof. apply sub_module_mismatch.not_sub_module. vm_compute. discriminate. Qed.

(** [var_type_le] excludes zero-sized arrays (a GNU extension): their address
    need not be strictly valid, so [denoteSymbol] gives them less than an
    incomplete array declaration. [cpp.prog] drops both declarations of [z]
    below: the incomplete one, and the one of size 0. *)
#[duplicates(error)]
cpp.prog z_decl prog cpp:{{
  extern int z[];
}}.

#[duplicates(error)]
cpp.prog zero_sized prog cpp:{{
  extern int z[];
  int z[0];
}}.

Example z_dropped :
  z_decl.(symbols) !! "z"%cpp_name = None /\ zero_sized.(symbols) !! "z"%cpp_name = None.
Proof. split; vm_compute; reflexivity. Qed.
