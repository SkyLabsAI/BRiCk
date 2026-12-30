(*
 * Copyright (c) 2020-2025 BlueRock Security, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)
Require Import skylabs.prelude.base.
Require Import skylabs.iris.extra.proofmode.proofmode.
Require Import iris.bi.lib.fractional.

Require Import skylabs.lang.cpp.bi.cfractional.
Require Import skylabs.prelude.arith.z_to_bytes.
Require Import skylabs.prelude.arith.builtins.
Require Import skylabs.lang.cpp.syntax.
Require Import skylabs.lang.cpp.semantics.
Require Import skylabs.lang.cpp.logic.arr.
Require Import skylabs.lang.cpp.logic.builtins.
Require Import skylabs.lang.cpp.logic.heap_pred.
Require Import skylabs.lang.cpp.logic.pred.
Require Import skylabs.lang.cpp.logic.z_to_bytes.

(**
[rawR q r]: the argument pointer points to [r : raw_byte] within the
C++ abstract machine.
*)
mlock Definition rawR `{Σ : cpp_logic, σ : genv} (q : cQp.t) (r : raw_byte) : Rep :=
  tptsto_fuzzyR Tbyte q (Vraw r).

(**
[rawsR q rs]: An array of raw bytes
*)
Definition rawsR `{Σ : cpp_logic, σ : genv} (q : cQp.t) (rs : list raw_byte) : Rep :=
  arrayR Tbyte (rawR q) rs.

(*
TODO: The axioms here should be at the level of [tptstoR], stated in
pred.v, and proved in simple_pred.v with the properties of [primR] and
[anyR] derived.

*)
(** The view of a primitive object as its bytes.

    A NaN has no such view. With Clang, two loads of one byte of a NaN can give
    two different integers, with no store between them (SkyLabsAI/BRiCk#802). But
    one [rawsR q rs] gives the same bytes to each load. Thus a proof could
    conclude, for example, that two copies of the byte are equal. This is sound
    but incomplete: a program that reads, compares or copies the bytes of a NaN
    has no proof (SkyLabsAI/BRiCk#803). [primR_to_blockR] still gives the storage. *)
Axiom primR_to_rawsR : ∀ `{Σ : cpp_logic, σ : genv} ty q v,
  is_nan v = false ->
  primR ty q v -|-
  Exists rs, [| raw_bytes_of_val σ ty v rs |] ** type_ptrR ty ** rawsR q rs.
(* ^^ TODO: rewrite this in terms of [tptstoR] *)

(** The storage of a primitive object, with its value forgotten. This holds for a
    NaN too: [blockR] does not say that its bytes have a value. *)
Axiom primR_to_blockR : ∀ `{Σ : cpp_logic, σ : genv} ty q v,
  primR ty q v |--
  Exists sz, [| size_of σ ty = Some sz |] ** type_ptrR ty ** blockR sz q.

Definition decodes {σ : genv} (endianness : endian) (sgn : signed) (l : list N) (z : Z) : Prop :=
  List.Forall (fun v => has_type_prop (Vn v) Tbyte) l /\
  _Z_from_bytes endianness sgn l = z.

(** [decodes_int sgn l z]: the bytes [l] encode [z] as an integer of
    signedness [sgn] in the byte order of the target. *)
Definition decodes_int {σ : genv} (sgn : signed) (l : list N) (z : Z) : Prop :=
  Reduce (decodes (genv_byte_order σ) sgn l z).
Notation decodes_uint := (decodes_int Unsigned).

(*
TODO (JH): Determine if we can axiomatize a more specific property and
use it to derive this reasoning principle.
*)
Axiom decode_int_anyR : ∀ `{Σ : cpp_logic, σ : genv} q sz sgn,
  anyR (Tnum sz sgn) q -|-
  anyR (Tarray Tuchar (int_rank.bytesN (genv_abi σ) sz)) q ** type_ptrR (Tnum sz sgn).
(* ^^ should be proven *)

(** [decode_int_anyR_abi] is the axiom [decode_int_anyR] with the ABI from
    [GenvAbiFor]. *)
Lemma decode_int_anyR_abi `{Σ : cpp_logic, σ : genv} q sz {info} {HA : GenvAbiFor σ sz info} sgn :
  anyR (Tnum sz sgn) q -|-
  anyR (Tarray Tuchar (int_rank.bytesN info sz)) q ** type_ptrR (Tnum sz sgn).
Proof. destruct HA as [[<-]]. apply decode_int_anyR. Qed.

Lemma decode_uint_anyR `{Σ : cpp_logic, σ : genv} q sz {info} {HA : GenvAbiFor σ sz info} :
  anyR (Tnum sz Unsigned) q -|-
  anyR (Tarray Tuchar (int_rank.bytesN info sz)) q ** type_ptrR (Tnum sz Unsigned).
Proof. apply: decode_int_anyR_abi. Qed.

(* JH: TODO: Determine what new axioms we should add here. *)
Axiom raw_byte_of_uint_eq : ∀ {σ : genv} sz x rs,
  raw_bytes_of_val σ (Tnum sz Unsigned) (Vint x) rs <->
  ∃ l, decodes_uint l x /\ raw_int_byte <$> l = rs /\ length l = N.to_nat (int_rank.bytesN (genv_abi σ) sz).
(** [raw_byte_of_uint_eq_abi] is the axiom [raw_byte_of_uint_eq] with the
    ABI from [GenvAbiFor]. *)
Lemma raw_byte_of_uint_eq_abi {σ : genv} sz {info} {HA : GenvAbiFor σ sz info} x rs :
  raw_bytes_of_val σ (Tnum sz Unsigned) (Vint x) rs <->
  ∃ l, decodes_uint l x /\ raw_int_byte <$> l = rs /\ length l = N.to_nat (int_rank.bytesN info sz).
Proof. destruct HA as [[<-]]. exact: raw_byte_of_uint_eq. Qed.

(** C++20 [basic.fundamental]/3: for each value [z] of a signed integer
    type, the congruent value of the corresponding unsigned type modulo 2^N
    has the same value representation, so every bit pattern is a value. *)
Axiom raw_bytes_of_val_signed_unsigned : ∀ {σ : genv} sz z rs,
  raw_bytes_of_val σ (Tnum sz Signed) (Vint z) rs <->
  int_rank.bound (genv_abi σ) sz Signed z /\
  raw_bytes_of_val σ (Tnum sz Unsigned) (Vint (to_unsigned_bits (int_rank.bitsN (genv_abi σ) sz) z)) rs.
(** [raw_bytes_of_val_signed_unsigned_abi] is the axiom
    [raw_bytes_of_val_signed_unsigned] with the ABI from [GenvAbiFor]. *)
Lemma raw_bytes_of_val_signed_unsigned_abi {σ : genv} sz {info} {HA : GenvAbiFor σ sz info} z rs :
  raw_bytes_of_val σ (Tnum sz Signed) (Vint z) rs <->
  int_rank.bound info sz Signed z /\
  raw_bytes_of_val σ (Tnum sz Unsigned) (Vint (to_unsigned_bits (int_rank.bitsN info sz) z)) rs.
Proof. destruct HA as [[<-]]. exact: raw_bytes_of_val_signed_unsigned. Qed.

Lemma raw_byte_of_int_eq {σ : genv} sz {info} {HA : GenvAbiFor σ sz info} sgn x rs :
  raw_bytes_of_val σ (Tnum sz sgn) (Vint x) rs <->
  ∃ l, decodes_int sgn l x /\ raw_int_byte <$> l = rs /\ length l = N.to_nat (int_rank.bytesN info sz).
Proof.
  have HA' := genv_abi_for (GenvAbiFor:=HA).
  destruct sgn; last exact: raw_byte_of_uint_eq_abi.
  have Hbits : (8 * int_rank.bytesN info sz)%N = int_rank.bitsN info sz
    by destruct sz => //=; case: (abi.long_size info).
  rewrite raw_bytes_of_val_signed_unsigned_abi raw_byte_of_uint_eq_abi.
  split.
  - intros (Hbound & l & [Htyped Hdecode] & Hrs & Hlen).
    exists l. split; last by auto.
    split; first done.
    rewrite _Z_from_bytes_signed Hlen N2Nat.id Hbits Hdecode.
    apply to_signed_unsigned_bits_roundtrip;
      destruct sz; rewrite /bitsize.bound /bitsize.min_val /bitsize.max_val /bits_min_val /bits_max_val in Hbound; simpl in *;
      try destruct (abi.long_size info); simpl in *; lia.
  - intros (l & [Htyped Hdecode] & Hrs & Hlen).
    have Hbound : int_rank.bound info sz Signed x.
    { have HlenN : lengthN l = int_rank.bytesN info sz by rewrite /lengthN Hlen N2Nat.id.
      have H := _Z_from_bytes_has_type_prop (genv_byte_order σ) sz Signed l HlenN.
      apply (iffRL (has_int_type sz Signed x)). rewrite -Hdecode. exact: H. }
    split; first done. exists l. split; last by auto.
    split; first done.
    rewrite _Z_from_bytes_signed Hlen N2Nat.id Hbits in Hdecode.
    rewrite -Hdecode trim_to_signed_bits_agree.
    symmetry. apply to_unsigned_bits_id.
    have H := _Z_from_bytes_Unsigned_bound (genv_byte_order σ) l.
    rewrite Hlen in H. destruct sz; simpl in *; try destruct (abi.long_size info); simpl in *; lia.
Qed.

Lemma raw_bytes_of_val_int_zeros {σ : genv} sz {info} {HA : GenvAbiFor σ sz info} sgn :
  raw_bytes_of_val σ (Tnum sz sgn) (Vint 0)
    (replicate (N.to_nat (int_rank.bytesN info sz)) (raw_int_byte 0)).
Proof.
  have HA' := genv_abi_for (GenvAbiFor:=HA).
  rewrite raw_byte_of_int_eq. exists (replicate (N.to_nat (int_rank.bytesN info sz)) 0%N).
  split; last (split; [by rewrite fmap_replicate | by rewrite length_replicate]).
  split; first (apply Forall_forall; intros n; rewrite elem_of_replicate; intros [-> _]; apply has_type_byte_bound; lia).
  rewrite -repeat_replicate; apply _Z_from_bytes_0s.
Qed.

Lemma raw_bytes_of_val_byte {σ : genv} (n : N) rs :
  has_type_prop (Vn n) Tbyte ->
  raw_bytes_of_val σ Tbyte (Vn n) rs <-> rs = [raw_int_byte n].
Proof.
  intros Hn%has_type_byte_bound. rewrite raw_byte_of_int_eq. split.
  - intros (l & [Htyped Hdecode] & <- & Hlen).
    destruct l as [|b l]; first discriminate.
    destruct l; last (simpl in Hlen; lia).
    inversion Htyped as [|? ? Hb _]; subst.
    apply has_type_byte_bound in Hb.
    rewrite _Z_from_bytes_singleton _get_byte_0_small_id Z.mod_small in Hdecode; last lia.
    have -> : b = n by lia. reflexivity.
  - intros ->. exists [n]. split; last done.
    split.
    + constructor; last constructor. by apply has_type_byte_bound.
    + by rewrite _Z_from_bytes_singleton _get_byte_0_small_id Z.mod_small; last lia.
Qed.

Lemma raw_bytes_of_val_float_intro {σ : genv} ft (f : float_type.car ft) :
  float_type.supported ft = true ->
  raw_bytes_of_val σ (Tfloat_ ft) (Vfloat ft f) (float_raw_bytes σ f).
Proof. intros Hft. apply raw_bytes_of_val_float; done. Qed.

Lemma raw_bytes_of_val_float_elim {σ : genv} ft (f : float_type.car ft) rs :
  float_type.supported ft = true ->
  raw_bytes_of_val σ (Tfloat_ ft) (Vfloat ft f) rs ->
  rs = float_raw_bytes σ f.
Proof. intros Hft. apply raw_bytes_of_val_float. exact Hft. Qed.

Definition float_bits_compatible (info : abi.t) (sz : int_rank.t) (ft : float_type.t) : Prop :=
  int_rank.bitsize info sz = float_type.bitsize ft /\
  float_type.bit_width ft = bitsize.bitsZ (float_type.bitsize ft).

Lemma unsigned_bitsize_bound bs z :
  (0 <= z < 2 ^ bitsize.bitsZ bs)%Z ->
  bitsize.bound bs Unsigned z.
Proof.
  destruct bs; rewrite /bitsize.bound /bitsize.min_val /bitsize.max_val /bits_min_val /bits_max_val /=; lia.
Qed.

Lemma float_to_bits_has_type_unsigned {σ : genv} sz {info} {HA : GenvAbiFor σ sz info} ft (f : float_type.car ft) :
  float_bits_compatible info sz ft ->
  has_type_prop (Vint (float_value.to_bits f)) (Tnum sz Unsigned).
Proof.
  have HA' := genv_abi_for (GenvAbiFor:=HA).
  intros [Hbits Hwidth].
  rewrite -has_int_type.
  rewrite Hbits.
  apply unsigned_bitsize_bound.
  rewrite -Hwidth.
  apply float_value.to_bits_range.
Qed.

(** Reverse raw-byte reinterpretation is axiomatized at this abstraction level:
    [raw_byte] deliberately does not expose an injective byte-to-[N] view, so
    the existing integer raw-byte characterization is not enough to reconstruct
    the byte list needed by [float_raw_bytes].  The compatibility premise
    excludes the current [Flongdouble] model, whose Flocq bit encoding does not
    occupy all 16 object bytes. *)
Axiom raw_bytes_of_val_unsigned_bits_to_float : forall {σ : genv} sz ft z rs,
  float_bits_compatible (genv_abi σ) sz ft ->
  raw_bytes_of_val σ (Tnum sz Unsigned) (Vint z) rs ->
  raw_bytes_of_val σ (Tfloat_ ft) (Vfloat ft (float_value.of_bits ft z)) rs.
(** [raw_bytes_of_val_unsigned_bits_to_float_abi] is the axiom
    [raw_bytes_of_val_unsigned_bits_to_float] with the ABI from
    [GenvAbiFor]. *)
Lemma raw_bytes_of_val_unsigned_bits_to_float_abi {σ : genv} sz {info} {HA : GenvAbiFor σ sz info} ft z rs :
  float_bits_compatible info sz ft ->
  raw_bytes_of_val σ (Tnum sz Unsigned) (Vint z) rs ->
  raw_bytes_of_val σ (Tfloat_ ft) (Vfloat ft (float_value.of_bits ft z)) rs.
Proof. destruct HA as [[<-]]. exact: raw_bytes_of_val_unsigned_bits_to_float. Qed.

Section with_Σ.
  Context `{Σ : cpp_logic} {σ : genv}.

  (** [rawR] *)

  #[global] Instance rawR_timeless : Timeless2 rawR.
  Proof. rewrite rawR.unlock. apply _. Qed.

  #[global] Instance rawR_cfractional : CFractional1 rawR.
  Proof. rewrite rawR.unlock. apply _. Qed.
  #[global] Instance rawR_as_cfractional : AsCFractional1 rawR.
  Proof. solve_as_cfrac. Qed.
  #[global] Instance rawR_cfrac_valid : CFracValid1 rawR.
  Proof. rewrite rawR.unlock. solve_cfrac_valid. Qed.

  #[global] Instance rawR_wellyped q r :
    Observe (pureR (has_type (Vraw r) Tbyte)) (rawR q r).
  Proof.
    rewrite -has_type_or_undef_nonundef// rawR.unlock. apply _.
  Qed.
  #[global] Instance _at_rawR_wellyped (p : ptr) q r :
    Observe (has_type (Vraw r) Tbyte) (p |-> rawR q r).
  Proof. apply _at_observe_pureR, _. Qed.

  #[global] Instance rawR_type_ptrR q r : Observe (type_ptrR Tbyte) (rawR q r).
  Proof. rewrite rawR.unlock. apply _. Qed.

  #[global] Instance rawR_nonnull q r : Observe nonnullR (rawR q r).
  Proof. rewrite rawR.unlock. apply _. Qed.

  #[global] Instance rawR_agree : AgreeCF1 rawR.
  Proof.
    intros. rewrite rawR.unlock. iIntros "R1 R2".
    iDestruct (observe_2 [| val_related _ _ _ |] with "R1 R2") as %?.
    eauto using val_related_Vraw.
  Qed.

  Lemma rawR_tptstoR_acc (p : ptr) q r :
    p |-> rawR q r |--
      Exists v', [| val_related Tbyte (Vraw r) v' |] ** p |-> tptstoR Tbyte q v' **
      (Forall (p' : ptr) q' v', [| val_related Tbyte (Vraw r) v' |] -* p' |-> tptstoR Tbyte q' v' -* p' |-> rawR q' r).
  Proof.
    rewrite rawR.unlock. by rewrite tptsto_fuzzyR_tptstoR_acc.
  Qed.

  Lemma rawR_ptr_congP_transport p1 p2 q r :
    ptr_congP σ p1 p2 |-- p1 |-> rawR q r -* p2 |-> rawR q r.
  Proof.
    iIntros "#P R".
    iDestruct (rawR_tptstoR_acc with "R") as "(%v' & V & R & HR)".
    iDestruct (_at_tptstoR_ptr_congP_transport with "P R") as "R".
    iApply ("HR" with "V R").
  Qed.

  Lemma rawR_offset_congP_transport (p : ptr) o1 o2 q r :
    offset_congP σ o1 o2 |--
    type_ptr Tbyte (p ,, o2) -*
    p ,, o1 |-> rawR q r -*
    p ,, o2 |-> rawR q r.
  Proof.
    iIntros "#O #T2 R".
    iDestruct (observe (type_ptr _ _) with "R") as "#T1".
    iApply (rawR_ptr_congP_transport with "[] R").
    by iApply offset_ptr_congP.
  Qed.

  (** [rawsR] *)

  (**
  NOTE: [rawsR] could have [Param] and [Proper] instances supporting
  [genv_le], [genv_eq].
  *)

  #[global] Instance rawsR_timeless q rs : Timeless (rawsR q rs).
  Proof. apply _. Qed.

  #[global] Instance rawsR_cfractional : CFractional1 rawsR.
  Proof. apply _. Qed.
  #[global] Instance rawsR_as_fractional : AsCFractional1 rawsR.
  Proof. solve_as_cfrac. Qed.

  Lemma rawsR_observe_frac_valid q rs :
    (0 < length rs) ->
    Observe [| cQp.frac q ≤ 1 |]%Qp (rawsR q rs).
  Proof.
    intros Hlen; rewrite /rawsR; induction rs;
      by [ simpl in Hlen; lia
         | rewrite arrayR_cons; apply _].
  Qed.

  Lemma rawsR_observe_agree q1 q2 rs1 rs2 :
    length rs1 = length rs2 ->
    Observe2 [| rs1 = rs2 |] (rawsR q1 rs1) (rawsR q2 rs2).
  Proof.
    generalize dependent rs2; induction rs1 as [| r1 ? ?]; intros * Hlen.
    - destruct rs2; [| simpl in Hlen; lia].
      rewrite /Observe2; iIntros "? ? !>"; by iPureIntro.
    - destruct rs2 as [| r2 ?]; [simpl in Hlen; lia |].
      rewrite !length_cons in Hlen; inversion Hlen.
      rewrite /rawsR !arrayR_cons;
        fold (rawsR q1 rs1);
        fold (rawsR q2 rs2).
      iIntros "(Htype_ptrR1 & HrawR1 & HrawsR1)
               (Htype_ptrR2 & HrawR2 & HrawsR2)".
      iDestruct (observe_2 [| r1 = r2 |] with "HrawR1 HrawR2") as %->.
      specialize (IHrs1 rs2 ltac:(auto)).
      iDestruct (observe_2 [| rs1 = rs2 |] with "HrawsR1 HrawsR2") as %->.
      iModIntro; by iPureIntro.
  Qed.

  (** Integer views of raw bytes require an in-range byte value. *)
  Lemma raw_int_byte_primR' q r n :
    has_type_prop (Vn n) Tbyte ->
    raw_int_byte n = r ->
    rawR q r -|- primR Tbyte q (Vn n).
  Proof.
    intros Hn <-. rewrite primR_to_rawsR //. split'.
    - iIntros "R". iExists [raw_int_byte n].
      rewrite /rawsR arrayR_singleton.
      iDestruct (observe (type_ptrR Tbyte) with "R") as "#T". iFrame "R T".
      iPureIntro. by apply raw_bytes_of_val_byte.
    - iIntros "(%rs & %Hraw & #T & R)".
      apply (raw_bytes_of_val_byte n rs Hn) in Hraw. subst rs.
      rewrite /rawsR arrayR_singleton. iDestruct "R" as "(_ & $)".
  Qed.
  Lemma raw_int_byte_primR q n :
    has_type_prop (Vn n) Tbyte ->
    rawR q (raw_int_byte n) -|- primR Tbyte q (Vn n).
  Proof. intros Hn. exact: raw_int_byte_primR'. Qed.

  Lemma rawsR_int_bytes q (l : list N) :
    List.Forall (fun n => has_type_prop (Vn n) Tbyte) l ->
    rawsR q (raw_int_byte <$> l) -|-
    arrayR Tbyte (fun n => primR Tbyte q (Vn n)) l.
  Proof.
    intros Hbytes. induction Hbytes as [|n l Hn Hl IH].
    - by rewrite /rawsR /= !arrayR_nil.
    - rewrite /rawsR /= !arrayR_cons raw_int_byte_primR//.
      rewrite /rawsR in IH. by rewrite IH.
  Qed.

  (** TODO: determine whether this is correct with respect to pointers *)
  Lemma decode_int_primR q sz {info} {HA : GenvAbiFor σ sz info} sgn (x : Z) :
    primR (Tnum sz sgn) q (Vint x) -|-
      Exists (rs : list raw_byte) (l : list N),
      (**
      Reconsider: We may only need one list and [raw_bytes_of_val σ
      (Tnum sz sgn) (Vint x) rs]
      *)
      [| decodes_int sgn l x |] **
      [| raw_int_byte <$> l = rs |] **
      [| length l = N.to_nat (int_rank.bytesN info sz) |] **
      type_ptrR (Tnum sz sgn) **
      arrayR Tbyte (fun c => primR Tbyte q (Vint c)) (Z.of_N <$> l).
  Proof.
    rewrite primR_to_rawsR //. f_equiv=>rs. rewrite raw_byte_of_int_eq. split'.
    - iIntros "(%Hraw & T & Rs)". destruct Hraw as (l & Hdec & <- & Hlen).
      iExists l. iFrame (Hdec Hlen) "T". iSplit; first done.
      by rewrite arrayR_fmap -(rawsR_int_bytes q l (proj1 Hdec)).
    - iIntros "(%l & %Hdec & <- & %Hlen & #T & Rs)". iFrame "T". iSplit; first eauto.
      by rewrite arrayR_fmap -(rawsR_int_bytes q l (proj1 Hdec)).
  Qed.

  Lemma decode_uint_primR q sz {info} {HA : GenvAbiFor σ sz info} (x : Z) :
    primR (Tnum sz Unsigned) q (Vint x) -|-
      Exists (rs : list raw_byte) (l : list N),
      [| decodes_uint l x |] **
      [| raw_int_byte <$> l = rs |] **
      [| length l = N.to_nat (int_rank.bytesN info sz) |] **
      type_ptrR (Tnum sz Unsigned) **
      arrayR Tbyte (fun c => primR Tbyte q (Vint c)) (Z.of_N <$> l).
  Proof. apply: decode_int_primR. Qed.

  #[global] Instance rawR_live_rep q r : LiveRep (rawR q r).
  Proof. rewrite rawR.unlock. apply _. Qed.

End with_Σ.

Module Endian.
  Section with_Σ.
    Context `{Σ : cpp_logic} {σ : genv}.

    Lemma decodes_uint_to_end :
      forall endianness sz l v,
        length l = N.to_nat (bitsize.bytesN sz) ->
        decodes endianness Unsigned l v ->
        decodes_uint l (to_end endianness sz v).
    Proof.
      move=> endianness sz l v Hsz [Hbyte Hdecode].
      rewrite /decodes in Hdecode.
      rewrite /decodes_int/to_end/to_little_end/to_big_end.
      split; first assumption.
      repeat case_match; eauto;
        rewrite z_to_bytes._Z_from_bytes_eq/z_to_bytes._Z_from_bytes_def;
        rewrite z_to_bytes._Z_from_bytes_eq/z_to_bytes._Z_from_bytes_def in Hdecode;
        [ | replace l with (rev (rev l)) by (apply rev_involutive)];
        erewrite z_to_bytes._Z_from_bytes_unsigned_le_bswap; eauto.
      by destruct sz.
      rewrite /bitsize.bytesNat length_rev.
      destruct sz; simpl in *; lia.
    Qed.

    Lemma decodes_Z_to_bytes_Unsigned sz {info} {HA : GenvAbiFor σ sz info} :
      forall (n : nat)  (endianness : endian) (z : Z),
        (int_rank.bytesNat info sz = n)%N ->
        has_type_prop z (Tnum sz Unsigned) ->
        decodes endianness Unsigned (_Z_to_bytes n endianness Unsigned z) z.
    Proof.
      have HA' := genv_abi_for (GenvAbiFor:=HA).
      intros * Hsz Hty; subst.
      rewrite /decodes.
      split.
      2: {
        erewrite _Z_from_to_bytes_roundtrip; try reflexivity.
        move: Hty.
        rewrite -has_int_type.
        rewrite/bitsize.bound/bitsize.min_val/bitsize.max_val.
        destruct sz; rewrite/int_rank.bytesN; simpl in *;
          try destruct (abi.long_size info); simpl in *; split; try lia.
      }
      exact: _Z_to_bytes_has_type_prop.
    Qed.

    Lemma raw_bytes_of_val_to_end_raw_int_byte (endianness : endian) sz {info} {HA : GenvAbiFor σ sz info} (z : Z) :
      has_type_prop z (Tnum sz Unsigned) ->
      raw_bytes_of_val σ (Tnum sz Unsigned) (to_end endianness (int_rank.bitsize info sz) z)
        (map raw_int_byte (_Z_to_bytes (int_rank.bytesNat info sz) endianness Unsigned z)).
    Proof.
      have HA' := genv_abi_for (GenvAbiFor:=HA).
      rewrite raw_byte_of_int_eq.
      exists (_Z_to_bytes (N.to_nat $ int_rank.bytesN info sz) endianness Unsigned z).
      intuition.
      2: by rewrite _Z_to_bytes_length //.
      apply: decodes_uint_to_end.
      { rewrite _Z_to_bytes_length. by rewrite int_rank.bytesN_ok. }
      apply: (decodes_Z_to_bytes_Unsigned sz); try reflexivity.
      by destruct sz.
    Qed.

    Lemma raw_bytes_of_val_to_big_end_raw_int_byte sz {info} {HA : GenvAbiFor σ sz info} (z : Z) :
      has_type_prop z (Tnum sz Unsigned) ->
      raw_bytes_of_val σ (Tnum sz Unsigned) (to_big_end (int_rank.bitsize info sz) z)
        (map raw_int_byte (_Z_to_bytes (int_rank.bytesNat info sz) Big Unsigned z)).
    Proof.
      intros H; apply (raw_bytes_of_val_to_end_raw_int_byte Big sz) in H.
      by rewrite /to_end/= in H.
    Qed.

    Lemma raw_bytes_of_val_to_little_end_raw_int_byte sz {info} {HA : GenvAbiFor σ sz info} (z : Z) :
      has_type_prop z (Tnum sz Unsigned) ->
      raw_bytes_of_val σ (Tnum sz Unsigned) (to_little_end (int_rank.bitsize info sz) z)
        (map raw_int_byte (_Z_to_bytes (int_rank.bytesNat info sz) Little Unsigned z)).
    Proof.
      intros H; apply (raw_bytes_of_val_to_end_raw_int_byte Little sz) in H.
      rewrite /to_end/= in H.
      by destruct sz.
    Qed.
  End with_Σ.
End Endian.
