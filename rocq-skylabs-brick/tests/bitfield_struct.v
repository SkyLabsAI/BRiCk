(*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)
Require Import skylabs.prelude.base.
Require Import skylabs.lang.cpp.logic.
Require Import skylabs.lang.cpp.parser.
Require Import skylabs.lang.cpp.parser.plugin.cpp2v.
Require Import skylabs.lang.cpp.syntax.supported.

(** * Classes with bit-fields

    A class whose bit-fields BRiCk supports is a [Gstruct]: its bit-fields
    are members with [mem_bitfield = Some w], and [bitfield_runs] groups
    them into memory locations (https://eel.is/c++draft/intro.memory#3). *)

cpp.prog source flags "-std=c++20 --target=x86_64-linux-gnu" prog cpp:{{
  class Incarnation {
    unsigned long block_ : 40;
    unsigned long tx_ : 24;
  public:
    Incarnation(unsigned long b, unsigned long t) : block_{b}, tx_{t} {}
    unsigned long block() const { return block_; }
  };

  struct Runs {
    int a : 3;      // run "a" = {a, b, (unnamed)}
    int b : 5;
    int : 4;
    int plain;      // ends the run
    int c : 2;      // run "c" = {c}
    int : 0;        // ends the run
    int : 3;        // run without a name: padding
    char sep;
    unsigned d : 4; // run "d" = {d}
  };

  struct Base { int x; };
  struct Derived : Base { unsigned f : 3; };
}}.

Definition fields_of (n : globname) : option (list (field_name.t * option N)) :=
  match source.(types) !! n with
  | Some (Gstruct s) => Some ((fun m => (m.(mem_name), m.(mem_bitfield))) <$> s.(s_fields))
  | _ => None
  end.

Definition runs_of (n : globname) : option (list (option ident * list ident)) :=
  match source.(types) !! n with
  | Some (Gstruct s) =>
      Some ((fun r => (run_name r, fst <$> run_fields r)) <$> bitfield_runs s.(s_fields))
  | _ => None
  end.

(** The translation unit is supported: no class is opaque. *)
Example bitfield_struct_supported : check.translation_unit source = [].
Proof. vm_compute. reflexivity. Qed.

Example incarnation_fields :
  fields_of "Incarnation" = Some [(Nid "block_", Some 40%N); (Nid "tx_", Some 24%N)].
Proof. vm_compute. reflexivity. Qed.

Example incarnation_runs :
  runs_of "Incarnation" = Some [(Some "block_"%pstring, ["block_"; "tx_"]%pstring)].
Proof. vm_compute. reflexivity. Qed.

Example incarnation_lookup :
  bitfield_lookup source "Incarnation" "tx_" =
    Some (Build_BitfieldInfo "block_" 24 Unsigned "unsigned long").
Proof. vm_compute. reflexivity. Qed.

(** Unnamed bit-fields get distinct anonymous names, and belong to their run
    (of nonzero width) or end it (of zero width). *)
Example runs_runs :
  runs_of "Runs" =
    Some [(Some "a"%pstring, ["a"; "b"]%pstring);
          (Some "c"%pstring, ["c"]%pstring);
          (None, []);
          (Some "d"%pstring, ["d"]%pstring)].
Proof. vm_compute. reflexivity. Qed.

Example derived_lookup :
  bitfield_lookup source "Derived" "f" = Some (Build_BitfieldInfo "f" 3 Unsigned "unsigned int").
Proof. vm_compute. reflexivity. Qed.

Section with_Sigma.
  Context `{Sigma : cpp_logic} {CU : genv} {MODd : source ⊧ CU}.

  (** A bit-field has no address: it has no offset, unlike the members
      that are objects. *)
  Lemma bitfield_no_offset : offset_of CU "Runs" (Nid "a") = None.
  Proof using MODd.
    rewrite /offset_of.
    have [s Hs] : exists s, source.(types) !! "Runs"%cpp_name = Some (Gstruct s).
    { eexists. vm_compute. reflexivity. }
    rewrite (glob_def_genv_compat_struct (Hσ := MODd) _ Hs).
    vm_compute in Hs. injection Hs as <-. vm_compute. reflexivity.
  Qed.

  Lemma plain_offset : offset_of CU "Runs" (Nid "plain") = Some 4%Z.
  Proof using MODd.
    rewrite /offset_of.
    have [s Hs] : exists s, source.(types) !! "Runs"%cpp_name = Some (Gstruct s).
    { eexists. vm_compute. reflexivity. }
    rewrite (glob_def_genv_compat_struct (Hσ := MODd) _ Hs).
    vm_compute in Hs. injection Hs as <-. vm_compute. reflexivity.
  Qed.
End with_Sigma.
