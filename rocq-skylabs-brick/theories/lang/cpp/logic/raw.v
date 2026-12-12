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
Axiom primR_to_rawsR : ∀ `{Σ : cpp_logic, σ : genv} ty q v,
  primR ty q v -|-
  Exists rs, [| raw_bytes_of_val σ ty v rs |] ** type_ptrR ty ** rawsR q rs.
(* ^^ TODO: rewrite this in terms of [tptstoR] *)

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
  anyR (Tarray Tuchar (int_rank.bytesN sz)) q ** type_ptrR (Tnum sz sgn).
(* ^^ should be proven *)

Lemma decode_uint_anyR : ∀ `{Σ : cpp_logic, σ : genv} q sz,
  anyR (Tnum sz Unsigned) q -|-
  anyR (Tarray Tuchar (int_rank.bytesN sz)) q ** type_ptrR (Tnum sz Unsigned).
Proof. intros. apply decode_int_anyR. Qed.

(** An uninitialized vector occupies [sz] uninitialized [unsigned char] bytes,
    matching [SimpleCPP.pure_encodes_vector]'s all-[Rundef] encoding for
    [Vundef]. *)
Axiom decode_vector_uninitR : ∀ `{Σ : cpp_logic, σ : genv} q elem n sz,
  size_of σ (Tvector elem n) = Some sz ->
  (0 < sz)%N ->
  uninitR (Tvector elem n) q -|-
  type_ptrR (Tvector elem n) **
  arrayR Tuchar (fun _ : unit => uninitR Tuchar q) (replicate (N.to_nat sz) ()).

(* JH: TODO: Determine what new axioms we should add here. *)
Axiom raw_byte_of_uint_eq : ∀ {σ : genv} sz x rs,
  raw_bytes_of_val σ (Tnum sz Unsigned) (Vint x) rs <->
  ∃ l, decodes_uint l x /\ raw_int_byte <$> l = rs /\ length l = N.to_nat (int_rank.bytesN sz).

(** C++20 [basic.fundamental]/3: for each value [z] of a signed integer
    type, the congruent value of the corresponding unsigned type modulo 2^N
    has the same value representation, so every bit pattern is a value. *)
Axiom raw_bytes_of_val_signed_unsigned : ∀ {σ : genv} sz z rs,
  raw_bytes_of_val σ (Tnum sz Signed) (Vint z) rs <->
  int_rank.bound sz Signed z /\
  raw_bytes_of_val σ (Tnum sz Unsigned) (Vint (to_unsigned_bits (int_rank.bitsN sz) z)) rs.

Lemma raw_byte_of_int_eq {σ : genv} sz sgn x rs :
  raw_bytes_of_val σ (Tnum sz sgn) (Vint x) rs <->
  ∃ l, decodes_int sgn l x /\ raw_int_byte <$> l = rs /\ length l = N.to_nat (int_rank.bytesN sz).
Proof.
  destruct sgn; last apply raw_byte_of_uint_eq.
  have Hbits : (8 * int_rank.bytesN sz)%N = int_rank.bitsN sz by destruct sz.
  rewrite raw_bytes_of_val_signed_unsigned raw_byte_of_uint_eq.
  split.
  - intros (Hbound & l & [Htyped Hdecode] & Hrs & Hlen).
    exists l. split; last by auto.
    split; first done.
    rewrite _Z_from_bytes_signed Hlen N2Nat.id Hbits Hdecode.
    apply to_signed_unsigned_bits_roundtrip;
      destruct sz; rewrite /bitsize.bound /bitsize.min_val /bitsize.max_val /bits_min_val /bits_max_val in Hbound; simpl in *; lia.
  - intros (l & [Htyped Hdecode] & Hrs & Hlen).
    have Hbound : int_rank.bound sz Signed x.
    { have HlenN : lengthN l = int_rank.bytesN sz by rewrite /lengthN Hlen N2Nat.id.
      have H := _Z_from_bytes_has_type_prop (genv_byte_order σ) sz Signed l HlenN.
      apply (proj2 (has_int_type sz Signed x)). by rewrite -Hdecode. }
    split; first done. exists l. split; last by auto.
    split; first done.
    rewrite _Z_from_bytes_signed Hlen N2Nat.id Hbits in Hdecode.
    rewrite -Hdecode trim_to_signed_bits_agree.
    symmetry. apply to_unsigned_bits_id.
    have H := _Z_from_bytes_Unsigned_bound (genv_byte_order σ) l.
    rewrite Hlen in H. destruct sz; simpl in *; lia.
Qed.

Lemma raw_bytes_of_val_int_zeros {σ : genv} sz sgn :
  raw_bytes_of_val σ (Tnum sz sgn) (Vint 0)
    (replicate (N.to_nat (int_rank.bytesN sz)) (raw_int_byte 0)).
Proof.
  rewrite raw_byte_of_int_eq. exists (replicate (N.to_nat (int_rank.bytesN sz)) 0%N).
  split; last (split; [by rewrite fmap_replicate | by rewrite length_replicate]).
  split; first (apply Forall_forall; intros n; rewrite elem_of_replicate; intros [-> _]; apply has_type_byte_bound; lia).
  rewrite -repeat_replicate; apply _Z_from_bytes_0s.
Qed.

(** Vector values are stored directly as their raw byte sequence [bs] in memory. *)
Axiom raw_bytes_of_val_vector : ∀ {σ : genv} elem n (bs : list N) rs,
  (0 < length bs)%nat ->
  size_of σ (Tvector elem n) = Some (N.of_nat (length bs)) ->
  List.Forall (fun b => (b < 256)%N) bs ->
  raw_bytes_of_val σ (Tvector elem n) (Vvec bs) rs <->
  rs = raw_int_byte <$> bs.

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

Definition float_bits_compatible (sz : int_rank.t) (ft : float_type.t) : Prop :=
  int_rank.bitsize sz = float_type.bitsize ft /\
  float_type.bit_width ft = bitsize.bitsZ (float_type.bitsize ft).

Lemma unsigned_bitsize_bound bs z :
  (0 <= z < 2 ^ bitsize.bitsZ bs)%Z ->
  bitsize.bound bs Unsigned z.
Proof.
  destruct bs; rewrite /bitsize.bound /bitsize.min_val /bitsize.max_val /bits_min_val /bits_max_val /=; lia.
Qed.

Lemma float_to_bits_has_type_unsigned {σ : genv} sz ft (f : float_type.car ft) :
  float_bits_compatible sz ft ->
  has_type_prop (Vint (float_value.to_bits f)) (Tnum sz Unsigned).
Proof.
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
  float_bits_compatible sz ft ->
  raw_bytes_of_val σ (Tnum sz Unsigned) (Vint z) rs ->
  raw_bytes_of_val σ (Tfloat_ ft) (Vfloat ft (float_value.of_bits ft z)) rs.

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
    intros Hn <-. rewrite primR_to_rawsR. split'.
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
  Lemma decode_int_primR q sz sgn (x : Z) :
    primR (Tnum sz sgn) q (Vint x) -|-
      Exists (rs : list raw_byte) (l : list N),
      (**
      Reconsider: We may only need one list and [raw_bytes_of_val σ
      (Tnum sz sgn) (Vint x) rs]
      *)
      [| decodes_int sgn l x |] **
      [| raw_int_byte <$> l = rs |] **
      [| length l = N.to_nat (int_rank.bytesN sz) |] **
      type_ptrR (Tnum sz sgn) **
      arrayR Tbyte (fun c => primR Tbyte q (Vint c)) (Z.of_N <$> l).
  Proof.
    rewrite primR_to_rawsR. f_equiv=>rs. rewrite raw_byte_of_int_eq. split'.
    - iIntros "(%Hraw & T & Rs)". destruct Hraw as (l & Hdec & <- & Hlen).
      iExists l. iFrame (Hdec Hlen) "T". iSplit; first done.
      by rewrite arrayR_fmap -(rawsR_int_bytes q l (proj1 Hdec)).
    - iIntros "(%l & %Hdec & <- & %Hlen & #T & Rs)". iFrame "T". iSplit; first eauto.
      by rewrite arrayR_fmap -(rawsR_int_bytes q l (proj1 Hdec)).
  Qed.

  Lemma decode_uint_primR q sz (x : Z) :
    primR (Tnum sz Unsigned) q (Vint x) -|-
      Exists (rs : list raw_byte) (l : list N),
      [| decodes_uint l x |] **
      [| raw_int_byte <$> l = rs |] **
      [| length l = N.to_nat (int_rank.bytesN sz) |] **
      type_ptrR (Tnum sz Unsigned) **
      arrayR Tbyte (fun c => primR Tbyte q (Vint c)) (Z.of_N <$> l).
  Proof. apply decode_int_primR. Qed.

  #[global] Instance rawR_live_rep q r : LiveRep (rawR q r).
  Proof. rewrite rawR.unlock. apply _. Qed.

  Lemma decode_vector_primR q elem n (bs : list N) :
    (0 < length bs)%nat ->
    size_of σ (Tvector elem n) = Some (N.of_nat (length bs)) ->
    List.Forall (fun b => (b < 256)%N) bs ->
    primR (Tvector elem n) q (Vvec bs) -|-
    type_ptrR (Tvector elem n) **
    arrayR Tbyte (fun b => primR Tbyte q (Vn b)) bs.
  Proof.
    intros Hpos Hsz Hbounds.
    have Htyped : List.Forall (fun b => has_type_prop (σ:=σ) (Vn b) Tbyte) bs.
    { eapply Forall_impl; [exact Hbounds | intros b Hb; apply has_type_byte_bound; exact Hb]. }
    rewrite primR_to_rawsR.
    split'.
    - iIntros "(%rs & %Hraw & #T & R)".
      apply (raw_bytes_of_val_vector elem n bs rs Hpos Hsz Hbounds) in Hraw.
      subst rs. iFrame "T". by rewrite rawsR_int_bytes.
    - iIntros "(#T & R)".
      iExists (raw_int_byte <$> bs). iFrame "T".
      rewrite rawsR_int_bytes//. iFrame "R".
      iPureIntro. by apply (raw_bytes_of_val_vector elem n bs _ Hpos Hsz Hbounds).
  Qed.

  #[local] Lemma arrayR_to_anyR_uchar {A} q (R : A -> Rep) (xs : list A) :
    (forall x, R x |-- anyR Tuchar q) ->
    arrayR Tuchar R xs |-- anyR (Tarray Tuchar (N.of_nat (length xs))) q.
  Proof.
    intros HR.
    induction xs as [|x xs IH].
    - rewrite /= arrayR_nil anyR_array_0 //.
    - simpl length. rewrite Nat2N.inj_succ arrayR_cons anyR_array_succ.
      iIntros "($ & Hx & Hxs)".
      iSplitL "Hx"; first by iApply HR.
      iStopProof. by f_equiv.
  Qed.

  (** One-way byte view of [anyR (Tvector elem n) q].
      The converse does NOT hold in general because
      [SimpleCPP.pure_encodes_vector] permits only all-concrete ([Vvec]) or
      all-[Rundef] ([Vundef]) encodings, not partially initialized byte arrays
      (such as [[Rval 0; Rundef]]). To reassemble vector ownership from bytes,
      use [decode_vector_primR] (all concrete bytes) or [decode_vector_uninitR]
      (all uninitialized bytes). *)
  Lemma decode_vector_anyR q elem n sz :
    size_of σ (Tvector elem n) = Some sz ->
    (0 < sz)%N ->
    anyR (Tvector elem n) q |--
    anyR (Tarray Tuchar sz) q ** type_ptrR (Tvector elem n).
  Proof.
    intros Hsz Hpos.
    rewrite anyR_tptstoR_val // decompose_type_unqual //= qualify_mut.
    iIntros "[%v Ht]".
    iDestruct (observe (pureR (has_type_or_undef v (Tvector elem n))) with "Ht") as "#Hty".
    rewrite has_type_or_undef_unfold pureR_or.
    iDestruct "Hty" as "[#Hht | %Hv]".
    - iAssert (pureR [| has_type_prop v (Tvector elem n) |]) as %Hhtp.
      { by rewrite -has_type_has_type_prop. }
      apply has_type_prop_vector in Hhtp.
      destruct Hhtp as (bs & -> & Hlen_pos & Hsz_bs & Hbounds).
      have Hlen_eq : N.of_nat (length bs) = sz by congruence.
      iAssert (primR (Tvector elem n) q (Vvec bs)) with "[Ht]" as "Hp".
      { rewrite primR.unlock initializedR.unlock.
        iSplit; first done. iFrame "Hht". by rewrite -tptsto_fuzzyR_intro. }
      rewrite (decode_vector_primR q elem n bs Hlen_pos Hsz_bs Hbounds).
      iDestruct "Hp" as "[#T Hbytes]". iFrame "T".
      rewrite -Hlen_eq.
      iApply (arrayR_to_anyR_uchar with "Hbytes").
      intros b. exact: primR_anyR.
    - subst v.
      rewrite -uninitR_tptstoR (decode_vector_uninitR q elem n sz Hsz Hpos).
      iDestruct "Ht" as "[#T Hbytes]". iFrame "T".
      iDestruct (arrayR_to_anyR_uchar q (fun _ : unit => uninitR Tuchar q)
        (replicate (N.to_nat sz) ()) (fun _ => uninitR_anyR Tuchar q) with "Hbytes") as "Harr".
      iEval (rewrite length_replicate N2Nat.id) in "Harr". iExact "Harr".
  Qed.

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

    Lemma decodes_Z_to_bytes_Unsigned:
      forall sz (n : nat)  (endianness : endian) (z : Z),
        (int_rank.bytesNat sz = n)%N ->
        has_type_prop z (Tnum sz Unsigned) ->
        decodes endianness Unsigned (_Z_to_bytes n endianness Unsigned z) z.
    Proof.
      intros * Hsz Hty; subst.
      rewrite /decodes.
      split.
      2: {
        erewrite _Z_from_to_bytes_roundtrip; try reflexivity.
        move: Hty.
        rewrite -has_int_type.
        rewrite/bitsize.bound/bitsize.min_val/bitsize.max_val.
        destruct sz; rewrite/int_rank.bytesN; simpl in *; split; try lia.
      }
      exact: _Z_to_bytes_has_type_prop.
    Qed.

    Lemma raw_bytes_of_val_to_end_raw_int_byte (endianness : endian) sz (z : Z) :
      has_type_prop z (Tnum sz Unsigned) ->
      raw_bytes_of_val σ (Tnum sz Unsigned) (to_end endianness (int_rank.bitsize sz) z)
        (map raw_int_byte (_Z_to_bytes (int_rank.bytesNat sz) endianness Unsigned z)).
    Proof.
      rewrite raw_byte_of_int_eq.
      exists (_Z_to_bytes (N.to_nat $ int_rank.bytesN sz) endianness Unsigned z).
      intuition.
      2: by rewrite _Z_to_bytes_length //.
      apply: decodes_uint_to_end.
      { rewrite _Z_to_bytes_length. by destruct sz. }
      apply: (decodes_Z_to_bytes_Unsigned sz); try reflexivity.
      by destruct sz.
    Qed.

    Lemma raw_bytes_of_val_to_big_end_raw_int_byte sz (z : Z) :
      has_type_prop z (Tnum sz Unsigned) ->
      raw_bytes_of_val σ (Tnum sz Unsigned) (to_big_end (int_rank.bitsize sz) z)
        (map raw_int_byte (_Z_to_bytes (int_rank.bytesNat sz) Big Unsigned z)).
    Proof.
      intros H; apply (raw_bytes_of_val_to_end_raw_int_byte Big) in H.
      by rewrite /to_end/= in H.
    Qed.

    Lemma raw_bytes_of_val_to_little_end_raw_int_byte sz (z : Z) :
      has_type_prop z (Tnum sz Unsigned) ->
      raw_bytes_of_val σ (Tnum sz Unsigned) (to_little_end (int_rank.bitsize sz) z)
        (map raw_int_byte (_Z_to_bytes (int_rank.bytesNat sz) Little Unsigned z)).
    Proof.
      intros H; apply (raw_bytes_of_val_to_end_raw_int_byte Little) in H.
      rewrite /to_end/= in H.
      by destruct sz.
    Qed.
  End with_Σ.
End Endian.
