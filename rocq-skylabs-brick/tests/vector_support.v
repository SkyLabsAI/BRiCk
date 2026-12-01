(*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)
Require Import Stdlib.NArith.BinNat.
Require Import Stdlib.Lists.List.
Require Import Stdlib.micromega.Lia.
Require Import skylabs.prelude.base.
Require Import skylabs.iris.extra.proofmode.proofmode.
Require Import skylabs.lang.cpp.syntax.
Require Import skylabs.lang.cpp.syntax.supported.
Require Import skylabs.lang.cpp.syntax.pretty.
Require Import skylabs.lang.cpp.syntax.typed.
Require Import skylabs.lang.cpp.semantics.genv.
Require Import skylabs.lang.cpp.semantics.values.
Require Import skylabs.lang.cpp.notations.
Require Import skylabs.lang.cpp.code_notations.
Require Import skylabs.lang.cpp.logic.
Require Import skylabs.lang.cpp.logic.raw.
Require Import skylabs.lang.cpp.model.simple_pred.
Require Import skylabs.lang.cpp.parser.
Require Import skylabs.lang.cpp.parser.plugin.cpp2v.

Import ListNotations.

#[check_types]
cpp.prog unaligned_vec_source flags "-std=c++20 --target=x86_64-linux-gnu" prog cpp:{{
typedef long long v4di __attribute__((__vector_size__(32)));
typedef long long v4di_u __attribute__((__vector_size__(32), __aligned__(1)));

struct PackedV {
  char tag;
  v4di_u v;
};

v4di_u copy_vu(const v4di_u *p) { return *p; }
void store_vu(v4di_u *p, v4di_u v) { *p = v; }
v4di_u read_packed(const PackedV &p) { return p.v; }
}}.

Abbreviation Tm256i := (Tvector Tlonglong 4).
Abbreviation Tm128i := (Tvector Tlonglong 2).
Abbreviation Tm256i_u := (Trealigned 1 Tm256i).

Example packed_vec_struct_translated :
  exists st,
    unaligned_vec_source.(types) !! "PackedV"%cpp_name = Some (Gstruct st) /\
    st.(s_size) = 33%N /\
    ((fun m => (m.(mem_name), m.(mem_type))) <$> st.(s_fields)) =
      [(Nid "tag"%pstring, Tchar); (Nid "v"%pstring, Tm256i_u)].
Proof.
  eexists; repeat split; reflexivity.
Qed.

Example support_accepts_m256i_type :
  check.type Tm256i = check.OK.
Proof. reflexivity. Qed.

Example support_accepts_m256i_u_type :
  check.type Tm256i_u = check.OK.
Proof. reflexivity. Qed.

Example m256i_and_m256i_u_distinct :
  Tm256i <> Tm256i_u.
Proof. discriminate. Qed.

(** Pretty-printing includes the lane count so distinct vector widths stay
    distinguishable in diagnostics. *)
Example pretty_vector_includes_lane_count :
  pretty.printT Tm256i <> pretty.printT Tm128i /\
  pretty.printT Tm256i = "__vector(long long, 4)"%pstring /\
  pretty.printT Tm128i = "__vector(long long, 2)"%pstring.
Proof.
  split; [discriminate | split; reflexivity].
Qed.

(** Vectors are NOT scalar-testable conditions in the checked AST typer. *)
Example vector_not_testable :
  trace.runO (typed.decltype.of_expr unaligned_vec_source (Eif (Ecast Cl2r (Evar "v"%pstring Tm256i)) (Eint 1 Tint) (Eint 0 Tint) Tint)) = None.
Proof. reflexivity. Qed.

Example size_of_m256i {σ : genv} :
  size_of σ Tm256i = Some 32%N.
Proof. reflexivity. Qed.

Example size_of_m256i_u {σ : genv} :
  size_of σ Tm256i_u = Some 32%N.
Proof. reflexivity. Qed.

Example align_of_m256i {σ : genv} :
  align_of (σ:=σ) Tm256i = Some 32%N.
Proof.
  by apply (align_of_vector Tlonglong 4 32).
Qed.

Example align_of_m256i_u {σ : genv} :
  align_of (σ:=σ) Tm256i_u = Some 1%N.
Proof.
  by apply (align_of_realigned 1 Tm256i 32).
Qed.

Example is_true_vvec_none :
  is_true (Vvec (repeat 0%N 32)) = None.
Proof. reflexivity. Qed.

Example has_type_prop_zero_m256i {σ : genv} :
  has_type_prop (σ:=σ) (Vvec (repeat 0%N 32)) Tm256i.
Proof.
  apply has_vector_type.
  - rewrite repeat_length. lia.
  - rewrite repeat_length. reflexivity.
  - set (k := 32%nat); induction k as [|k IH]; simpl; constructor; [lia | exact IH].
Qed.

Example has_type_prop_zero_m256i_u {σ : genv} :
  has_type_prop (σ:=σ) (Vvec (repeat 0%N 32)) Tm256i_u.
Proof. apply has_type_prop_realigned, has_type_prop_zero_m256i. Qed.

Example support_rejects_zero_len_vector :
  check.type (Tvector Tint 0) <> check.OK.
Proof. discriminate. Qed.

Example support_rejects_struct_elem_vector :
  check.type (Tvector (Tnamed "Foo") 4) <> check.OK.
Proof. discriminate. Qed.

Example support_rejects_non_pow2_vector_size :
  check.type (Tvector Tint 3) <> check.OK.
Proof. discriminate. Qed.

Example align_of_overaligned_vector {σ : genv} :
  align_of (σ:=σ) (Trealigned 32 (Tvector Tint 4)) = Some 32%N.
Proof. by apply (align_of_realigned 32 (Tvector Tint 4) 16). Qed.

Example no_array_of_overaligned_vectors {σ : genv} :
  size_of σ (Tarray (Trealigned 32 (Tvector Tint 4)) 2) = None.
Proof. reflexivity. Qed.

Example align_of_const_cu32 {σ : genv} :
  align_of (σ:=σ) (Tconst (Tvector Tlonglong 4)) = Some 32%N.
Proof.
  rewrite -align_of_erase_qualifiers /=.
  by apply (align_of_vector Tlonglong 4 32).
Qed.

Example align_of_const_cv1 {σ : genv} :
  align_of (σ:=σ) (Tconst (Trealigned 1 Tm256i)) = Some 1%N.
Proof.
  rewrite -align_of_erase_qualifiers /=.
  by apply (align_of_realigned 1 Tm256i 32).
Qed.

(** Model check: partially initialized bytes [[Rval 0; Rundef]] have no
    [SimpleCPP.pure_encodes] witness at [Tvector Tuchar 2], justifying why
    [decode_vector_anyR] is one-way while [decode_vector_uninitR] and
    [decode_vector_primR] are bidirectional. *)
Section vector_encoding_model.
  Context {thread_info : biIndex} {Σ : gFunctors}
    {Hlogic : SimpleCPP.cpp_logic thread_info Σ} {σ : genv}.

  Example simple_vector_rejects_partial_init v :
    ~ SimpleCPP.pure_encodes (σ:=σ) (Tvector Tuchar 2) v
        [SimpleCPP.Rval 0%N; SimpleCPP.Rundef].
  Proof.
    rewrite /SimpleCPP.pure_encodes /SimpleCPP.encoding_type /= /SimpleCPP.pure_encodes_vector /=.
    intros [_ Hv].
    destruct v; try contradiction.
    - destruct Hv as (_ & _ & Heq).
      destruct l as [|b0 [|b1 bs']]; simpl in Heq; discriminate.
    - simpl in Hv; discriminate.
  Qed.
End vector_encoding_model.

Section vector_logic_checks.
  Context `{Σ : cpp_logic} {σ : genv}.

  Example vector_anyR_forward q :
    anyR Tm256i q |-- anyR (Tarray Tuchar 32) q ** type_ptrR Tm256i.
  Proof.
    exact: (decode_vector_anyR q Tlonglong 4 32 eq_refl ltac:(lia)).
  Qed.

  Example vector_uninitR_roundtrip q :
    uninitR Tm256i q -|-
    type_ptrR Tm256i **
    arrayR Tuchar (fun _ : unit => uninitR Tuchar q) (replicate 32 ()).
  Proof.
    exact: (decode_vector_uninitR q Tlonglong 4 32 eq_refl ltac:(lia)).
  Qed.
End vector_logic_checks.
