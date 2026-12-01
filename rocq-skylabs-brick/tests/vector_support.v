(*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)
Require Import Stdlib.NArith.BinNat.
Require Import Stdlib.Lists.List.
Require Import Stdlib.micromega.Lia.
Require Import skylabs.lang.cpp.syntax.
Require Import skylabs.lang.cpp.syntax.supported.
Require Import skylabs.lang.cpp.semantics.genv.
Require Import skylabs.lang.cpp.semantics.values.

Import ListNotations.

Abbreviation Tm256i := (Tvector Tlonglong 4).
Abbreviation Tm256i_u := (Trealigned 1 Tm256i).

Example support_accepts_m256i_type :
  check.type Tm256i = check.OK.
Proof. reflexivity. Qed.

Example support_accepts_m256i_u_type :
  check.type Tm256i_u = check.OK.
Proof. reflexivity. Qed.

Example m256i_and_m256i_u_distinct :
  Tm256i <> Tm256i_u.
Proof. discriminate. Qed.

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
