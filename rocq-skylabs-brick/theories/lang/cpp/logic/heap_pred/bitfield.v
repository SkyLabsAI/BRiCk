(*
 * Copyright (C) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)
(** * Bit-fields: values and ownership

    A memory location (<https://eel.is/c++draft/intro.memory#3>) is either an
    object of scalar type or a maximal sequence of adjacent bit-fields of
    nonzero width, which we call a _run_ and name after its first named
    bit-field. [bitfield_lookup] (in ../../syntax/translation_unit.v)
    describes the supported bit-fields of each class with [BitfieldInfo].

    This file provides:
    - [bitfield.trunc] and [bitfield.in_range], the values of a bit-field;
    - [bitfieldsR], the ownership of one run, axiomatised without a model.

    There is deliberately no lemma changing the live fields of a
    [bitfieldsR], and no conversion to or from raw bytes or [tblockR]. Only
    the semantics changes the live fields: construction adds each field when
    it is initialized ([wpi_members] in ../func.v). As for [primR],
    [wp_const] (in ../const.v) changes the <<const>>-ness of the fraction.
    The ownership of a class ([struct_defR] in everywhere.v, hence [anyR])
    includes one [bitfieldsR] for each named run. Expressions on bit-fields
    are in [../expr_bitfield.v]. *)
Require Import skylabs.prelude.base.
Require Import skylabs.prelude.arith.operator.
Require Import skylabs.iris.extra.proofmode.proofmode.
Require Import skylabs.iris.extra.bi.fractional.
Require Import skylabs.lang.cpp.syntax.
Require Import skylabs.lang.cpp.semantics.
Require Import skylabs.lang.cpp.bi.spec.cfrac_splittable.
Require Import skylabs.lang.cpp.logic.heap_pred.prelude.

#[local] Open Scope Z_scope.

Module bitfield.

  (** [trunc s w v] is the value that a bit-field of width [w] and
      signedness [s] holds after storing [v]: [v] modulo [2^w], sign-extended
      if [s] is [Signed] (<https://eel.is/c++draft/conv.integral#3>, which
      Clang and GCC also follow before C++20). *)
  Definition trunc (s : signed) (w : N) (v : Z) : Z :=
    match s with
    | Signed => to_signed_bits w v
    | Unsigned => trim w v
    end.

  (** [in_range s w v] holds when [v] is a value of a bit-field of width [w]
      and signedness [s]. *)
  Definition in_range (s : signed) (w : N) (v : Z) : Prop :=
    match s with
    | Signed => - 2 ^ (Z.of_N w - 1) <= v < 2 ^ (Z.of_N w - 1)
    | Unsigned => 0 <= v < 2 ^ Z.of_N w
    end.

  #[global] Instance in_range_dec s w v : Decision (in_range s w v).
  Proof. destruct s; rewrite /in_range; apply _. Defined.

  Lemma trunc_in_range s w v : w <> 0%N -> in_range s w (trunc s w v).
  Proof.
    move=> Hw. have Hpos : 0 < 2 ^ Z.of_N w by apply Z.pow_pos_nonneg; lia.
    have Hhalf : 2 ^ Z.of_N w = 2 * 2 ^ (Z.of_N w - 1).
    { rewrite -Z.pow_succ_r; [f_equal|]; lia. }
    destruct s; rewrite /trunc /in_range.
    - rewrite /to_signed_bits bool_decide_eq_false_2 //; cbv zeta.
      have := Z.mod_pos_bound v (2 ^ Z.of_N w) Hpos.
      case_bool_decide; lia.
    - rewrite /trim. by apply Z.mod_pos_bound.
  Qed.

  Lemma trunc_id s w v : in_range s w v -> trunc s w v = v.
  Proof.
    destruct s; rewrite /trunc /in_range.
    - by move=> ?; apply to_signed_bits_spec_low.
    - by move=> ?; apply to_unsigned_bits_id.
  Qed.

  (** [wf tu cls run fs m] is what [bitfieldsR cls run q fs m] guarantees
      about its arguments, given the bit-field descriptions [tu] of the
      program: [m] only has values for fields in [fs], [fs] only has fields
      of the run [run] of [cls], and every value is in the range of its
      field. *)
  Definition wf (tu : translation_unit) (cls : globname) (run : ident)
      (fs : gset ident) (m : gmap ident Z) : Prop :=
    dom m ⊆ fs /\
    (forall f, f ∈ fs ->
      exists info, bitfield_lookup tu cls f = Some info /\ info.(bf_run) = run) /\
    (forall f v, m !! f = Some v ->
      exists info, bitfield_lookup tu cls f = Some info /\
        in_range info.(bf_signed) info.(bf_width) v).

  (** [writable info] holds if the declared type of the bit-field [info] is
      not <<const>>. A write also needs the whole memory location, as a
      mutable fraction. *)
  Definition writable (info : BitfieldInfo) : bool :=
    negb (q_const (decompose_type info.(bf_type)).1).

  (** The descriptions agree in compatible translation units: a [Gstruct]
      is compatible only with itself (see [GlobDecl_le]). *)
  Lemma bitfield_lookup_sub_module tu1 tu2 cls f info :
    sub_module tu1 tu2 ->
    bitfield_lookup tu1 cls f = Some info ->
    bitfield_lookup tu2 cls f = Some info.
  Proof.
    rewrite /bitfield_lookup => Hsub.
    case Hl : (tu1.(types) !! cls) => [[]|] //.
    by rewrite (sub_module_preserves_gstruct _ _ _ _ Hsub Hl).
  Qed.

End bitfield.

(** ** Ownership of a run of bit-fields: axiomatised, without a model

    [bitfieldsR cls run q fs m] is fraction [q] of the bit-fields [fs] of
    the memory location [run] of the object of class [cls] at the pointer it
    is placed at. [fs] holds the fields whose lifetime has begun: all named
    bit-fields of the run, except during construction (see [wpi_members] in
    ../func.v). [m] maps fields to their values; a field absent from [m] is
    indeterminate.

    The fraction [q] carries <<const>>-ness as for [primR]: a bit-field is
    <<const>> if [q] is, or if its declared type is (see [writable]). Writes
    need the whole location as [1$m]; reads need the field's value in [m].

    NOTE: [bitfieldsR] has no model. Its properties are the axioms below,
    which are all it offers; keep them minimal. In particular nothing relates
    it to the bytes of the object or to [tblockR]. *)
Parameter bitfieldsR : forall `{Σ : cpp_logic} {σ : genv}
  (cls : globname) (run : ident) (q : cQp.t) (fs : gset ident) (m : gmap ident Z), Rep.
#[global] Arguments bitfieldsR {_ _ _ _} _%_cpp_name _%_pstring _%_cQp _ _ : assert.

Section bitfieldsR_axioms.
  Context `{Σ : cpp_logic} {σ : genv}.

  (** [bitfieldsR] is ownership: it is timeless, ... *)
  #[global] Declare Instance bitfieldsR_timeless cls run q fs m : Timeless (bitfieldsR cls run q fs m).

  (** ... it splits and combines by its fraction, for fixed [fs] and [m], ... *)
  #[global] Declare Instance bitfieldsR_cfractional cls run : CFractional2 (bitfieldsR cls run).

  (** ... and its fraction is at most [1]. *)
  #[global] Declare Instance bitfieldsR_cfrac_valid cls run : CFracValid2 (bitfieldsR cls run).

  (** Two fractions of a run agree on the live fields and the values. *)
  #[global] Declare Instance bitfieldsR_agree cls run q1 q2 fs1 fs2 m1 m2 :
    Observe2 [| fs1 = fs2 /\ m1 = m2 |]
      (bitfieldsR cls run q1 fs1 m1) (bitfieldsR cls run q2 fs2 m2).

  (** The fields and values agree with the descriptions of the program's
      bit-fields (see [bitfield.wf]). *)
  #[global] Declare Instance bitfieldsR_wf cls run q fs m :
    Observe [| bitfield.wf σ.(genv_tu) cls run fs m |] (bitfieldsR cls run q fs m).
End bitfieldsR_axioms.

(** ** Derived properties *)
Section bitfieldsR.
  Context `{Σ : cpp_logic} {σ : genv}.

  #[global] Instance bitfieldsR_as_cfractional cls run :
    AsCFractional2 (bitfieldsR cls run).
  Proof. solve_as_cfrac. Qed.

  #[global] Instance bitfieldsR_cfrac_splittable cls run :
    CFracSplittable_2 (bitfieldsR cls run).
  Proof. solve_cfrac. Qed.

  Lemma bitfieldsR_agree_at (p : ptr) cls run q1 q2 fs1 fs2 m1 m2 :
    p |-> bitfieldsR cls run q1 fs1 m1 ** p |-> bitfieldsR cls run q2 fs2 m2
    |-- [| fs1 = fs2 /\ m1 = m2 |].
  Proof. iIntros "[R1 R2]". iApply (observe_2 with "R1 R2"). Qed.

  (** Ownership of a run with any values splits and combines by its
      fraction: the values of two fractions agree. *)
  #[global] Instance bitfieldsR_any_cfractional cls run fs :
    CFractional (fun q => Exists m, bitfieldsR cls run q fs m).
  Proof.
    intros q1 q2. iSplit.
    - iIntros "[%m [R1 R2]]". iSplitL "R1"; by iExists m.
    - iIntros "[[%m1 R1] [%m2 R2]]".
      iDestruct (observe_2 [| fs = fs /\ m1 = m2 |] with "R1 R2") as %[_ Hm].
      subst m2. iExists m1. iCombine "R1 R2" as "$".
  Qed.

  Lemma bitfieldsR_wf_at (p : ptr) cls run q fs m :
    p |-> bitfieldsR cls run q fs m |-- [| bitfield.wf σ.(genv_tu) cls run fs m |].
  Proof. iIntros "R". iApply (observe with "R"). Qed.
End bitfieldsR.

(** ** Beginning the lifetime of a bit-field

[bitfield_init cls this info f oz Q] begins the lifetime of the bit-field
[f] (described by [info]) of the object [this] of class [cls], with the
value [oz] reduced to the width of [f], or with an indeterminate value if
[oz] is [None], then proceeds as [Q].

The first named bit-field of a run, whose name is the name of the run
([bf_run]), brings the ownership of the run; each later one is added to
the live fields of the run (see [bitfieldsR]). Construction
([wpi_members] in ../func.v) and aggregate initialization
([wp_struct_initlist] in ../expr.v) use it. Until then, no rule can
access a bit-field: its lifetime has not begun
(https://eel.is/c++draft/basic.life#1).

NOTE: [bitfield_init] creates the ownership of a run from nothing, like
the initialization of other members. This is sound only because every
rule that uses it initializes each member of an object at most once,
in storage that it obtained as a whole ([tblockR]). A new rule that
initializes the members of one object twice (e.g. zero-initialization
followed by a constructor) must not call [bitfield_init] twice.
*)
Definition bitfield_init `{Σ : cpp_logic, σ : genv} (cls : globname) (this : ptr)
    (info : BitfieldInfo) (f : ident) (oz : option Z) (Q : mpred) : mpred :=
  let run := info.(bf_run) in
  let set (fs : gset ident) (m : gmap ident Z) :=
    let m' :=
      if oz is Some z then <[f := bitfield.trunc info.(bf_signed) info.(bf_width) z]> m
      else m
    in
    this |-> bitfieldsR cls run 1$m ({[f]} ∪ fs) m' -* Q
  in
  if bool_decide (run = f) then set ∅ ∅
  else Exists fs m, [| f ∉ fs |] ** this |-> bitfieldsR cls run 1$m fs m ** set fs m.

Section bitfield_init.
  Context `{Σ : cpp_logic, σ : genv}.

  Lemma bitfield_init_frame cls this info f oz Q Q' :
    Q -* Q' |-- bitfield_init cls this info f oz Q -* bitfield_init cls this info f oz Q'.
  Proof.
    rewrite /bitfield_init. iIntros "HQ". case_bool_decide.
    { iIntros "W R". iApply "HQ". by iApply "W". }
    iIntros "(%fs & %m & % & R & W)". iExists fs, m. iFrame "R %".
    iIntros "R". iApply "HQ". by iApply "W".
  Qed.

End bitfield_init.
