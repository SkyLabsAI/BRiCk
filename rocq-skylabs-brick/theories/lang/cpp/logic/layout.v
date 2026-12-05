(*
 * Copyright (c) 2020-2023 BlueRock Security, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)
Require Import skylabs.prelude.base.
Require Import skylabs.prelude.numbers.
Require Import skylabs.prelude.list.
Require Import skylabs.iris.extra.proofmode.proofmode.

Require Import skylabs.prelude.arith.z_to_bytes.
Require Import skylabs.lang.cpp.syntax.
Require Import skylabs.lang.cpp.logic.pred.
Require Import skylabs.lang.cpp.logic.path_pred.
Require Import skylabs.lang.cpp.logic.heap_pred.
Require Import skylabs.lang.cpp.logic.translation_unit.
Require Import skylabs.lang.cpp.semantics.
Require Import skylabs.lang.cpp.logic.arr.
Require Export skylabs.lang.cpp.logic.raw.

Require Import skylabs.iris.extra.bi.linearity.

Section with_Σ.
  Context `{Σ : cpp_logic} {σ : genv}.

  (* Convert a <<struct>> to its raw representation.
  Justified by the concept of object representation.
  https://eel.is/c++draft/basic.types.general#def:representation,object

  DISABLED as unused and unsound. Take this code:
  <<
    struct E { };                  // POD, size_of = 1, occupies 0 bytes as a base
    struct D : E { unsigned char c; };   // standard-layout, size_of = 1, [c] at offset 0
  >>
  [sizeof(E) = 1], but [E] subobjects in [D] complete objects occupy 0 bytes.

  We end up with both the base class and [D]'s first field claiming to own the first raw byte,
  so, if we enable [eval_o_base] (which holds in models), we can prove
  <<
  structR "E" q |-- Exists r : raw_byte, rawR q r.

  offset_cong σ (o_base σ "D" "E") (o_field σ "D::c").

  p ,, o_base σ "D" "E" |-> structR "E" 1$m **
  p ,, o_field σ "D::c" |-> anyR Tbyte 1$m
  |-- False.

  p |-> anyR "D" 1$m |-- False.
  >>

  See https://github.com/SkyLabsAI/BRiCk/issues/310 for the follow-up work.
  *)
  (*
  Axiom struct_to_raw : forall cls st rss q,
    glob_def σ cls = Some (Gstruct st) ->
    st.(s_layout) ∈ [POD;Standard] ->
       structR cls q **
       ([∗ list] b ∈ st.(s_bases),
          Exists rs, [| rss !! FieldOrBase.Base b.1 = Some rs |] ** _base cls b.1 |-> rawsR q rs) **
       ([∗ list] fld ∈ st.(s_fields),
          Exists rs, [| rss !! FieldOrBase.Field fld.(mem_name) = Some rs |] **
            _field (Field cls fld.(mem_name)) |-> rawsR q rs)
    -|- type_ptrR (Tnamed cls) **
      Exists rs, rawsR q rs ** [| raw_bytes_of_struct σ cls rss rs |].
   *)

  #[local] Definition implicit_destruct_ty (ty : type) :=
    anyR ty 1$m |-- |={↑pred_ns}=> tblockR ty 1$m.

  (** implicit destruction of a primitive *)
  Axiom implicit_destruct_int : forall sz sgn, Reduce (implicit_destruct_ty (Tnum sz sgn)).
  Axiom implicit_destruct_bool : Reduce (implicit_destruct_ty Tbool).
  Axiom implicit_destruct_nullptr : Reduce (implicit_destruct_ty Tnullptr).
  Axiom implicit_destruct_ptr : forall ty, Reduce (implicit_destruct_ty (Tptr ty)).
  Axiom implicit_destruct_member_pointer : forall cls ty, Reduce (implicit_destruct_ty (Tmember_pointer cls ty)).
  (** ^^ TODO: the above axioms need to be lowered or proven. They are not provable
      now because we can not decompose [tptsto ty q Vundef] (which is what we
      get from [anyR]). *)

  (** implicit destruction of a struct.
  XXX: Incompatible with [eval_o_base]. *)
  (* Axiom implicit_destruct_struct
  : forall cls st q,
      glob_def σ cls = Some (Gstruct st) ->
      st.(s_trivially_destructible) ->
      cQp.frac q = 1%Qp ->
          type_ptrR (Tnamed cls)
      |-- (Reduce (struct_defR tblockR cls st q)) -*
          |={↑pred_ns}=> tblockR (Tnamed cls) q. *)

  (** ** The storage of a union

  [unionR cls q o] owns the bytes of the union object that are not the
  storage of the active member [o]. If there is no active member ([o] is
  [None]), it owns all the bytes of the union object. This is the reading
  that [wp_union_copy] and [wp_union_self_copy] use, and it is the way
  [structR] owns the padding between the fields of a structure.
  [tblockR (Tnamed cls) 1$m] is the same bytes without an object on them.

  The constructor of a union with no initializer gives [unionR cls 1$m None]
  for the block that it takes (see [wp_union_initializer_list]). The
  destructor takes it back and returns the block (see [wp_dtor]). The
  destructor is the only step that ends the lifetime of the union object, as
  for a structure, where the destructor takes [structR]. There is no rule that
  turns [unionR] into [tblockR] outside the destructor: such a rule would
  give the block to a union that is alive, and then the destructor, which only
  takes [unionR], could not be called once only.

  [union_forget_member] moves the storage of the active member to [unionR],
  after the lifetime of the member has ended. It only groups bytes again: no
  object starts or ends. The caller gets [tblockR] for the member from the
  destructor of the member, from [implicit_destruct_int] and the like, or
  from the destructor call that ends the lifetime of a member of a class type.

  The rule needs full ownership ([1$m]). Only the sole owner can regroup the
  bytes, and [unionR_agree] ties the active member of all fractions of a union
  together. A member that is still alive is not covered: the rule needs its
  storage as [tblockR] and not as [anyR]. The conversion from [anyR] to
  [tblockR] depends on the type of the member, see [anyR_union_forget]. In
  particular there is no rule for a member of a class type, because
  [implicit_destruct_struct] is not sound (see above).

  The rule does not need the destructor of the union to be trivial: it does
  not end any lifetime.

  The rule relies on the layout that cpp2v prints: every member of the union
  is at offset 0, and its storage is inside the storage of the union. Unions
  with bit-fields are not [Gunion]s (see [o_bitfields]).

  "The bytes of the union object" and "the storage of member [i]" mean the
  storage at the place of the object, as for [tblockR]: a union or a member
  that is a <<[[no_unique_address]]>> subobject has only its data size. The
  storage of a member of class type is inside the data size of the union,
  because clang uses the data size of such a member for the data size of the
  union. [wp_union_copy] does not apply to a union with such a member, see
  there.

  The reverse of [union_forget_member] is not a rule here: it is
  [wp_union_start] (below), a part of the two operations that create the
  object of a member that is not alive: the assignment that starts the
  lifetime of a member ([wp_lval_assign_union] in [logic/expr.v]) and a
  non-allocating new-expression in the storage of a member
  ([wp_new_union_member] in [logic/new_delete.v], for example
  <<new (&u.m) T(args)>>). The step needs one more condition: the alignment
  of the member must divide the alignment of the union
  ([union_member_aligned]). A ghost rule for the reverse direction alone
  would give the storage of a member that has no object, outside of an
  operation that creates one.

  [type_ptr_o_field_union] gives [type_ptr] (an address fact, not an object)
  of a member from [type_ptr] of the union, with the same alignment
  condition. The evaluation of <<&u.m>> needs it when [m] is not alive. *)
  Axiom union_forget_member : forall (cls : globname) (un : decl.Union) (i : nat) (m : Member),
    glob_def σ cls = Some (Gunion un) ->
    un.(u_fields) !! i = Some m ->
        unionR cls 1$m (Some i) **
        _field (Field cls m.(mem_name)) |-> tblockR (erase_qualifiers m.(mem_type)) 1$m
    |-- unionR cls 1$m None.

  (** A union object with every member at [anyR], whose members can be
  destroyed to [tblockR], is a union object with no active member.
  [anyR_union] gives the active member. The caller shows the premise for each
  member, e.g. with [implicit_destruct_int]. A [const] member is not covered,
  because [implicit_destruct_ty] needs a mutable [anyR]. *)
  Lemma anyR_union_forget cls un :
    glob_def σ cls = Some (Gunion un) ->
    (forall i m, un.(u_fields) !! i = Some m ->
       (mut_type m 1$m).1 = (1$m)%cQp /\
       anyR (mut_type m 1$m).2 1$m |-- |={↑pred_ns}=> tblockR (erase_qualifiers m.(mem_type)) 1$m) ->
    anyR (Tnamed cls) 1$m |-- |={↑pred_ns}=> unionR cls 1$m None.
  Proof.
    intros Hg Hm. rewrite (anyR_union cls un 1$m Hg) /union_defR.
    iDestruct 1 as (o) "[U M]". destruct o as [i|].
    - iDestruct "M" as (m Hf) "M". destruct (Hm _ _ Hf) as [Hq Hd].
      rewrite /= Hq.
      iAssert (_field (Field cls m.(mem_name)) |->
        (|={↑pred_ns}=> tblockR (erase_qualifiers m.(mem_type)) 1$m))%I with "[M]" as "M".
      { by iApply (_offsetR_mono with "M"). }
      rewrite _offsetR_fupd. iMod "M".
      iModIntro. iApply union_forget_member; [done|exact Hf|]. iFrame.
    - iModIntro. iFrame.
  Qed.

  (** [union_member_prim m] holds if [m] has an unqualified scalar type for
  which [implicit_destruct_int] and the like give [anyR] to [tblockR]. It is
  a check that a computation can decide for the members of a union. *)
  Definition union_member_prim (m : Member) : bool :=
    match m.(mem_type) with
    | Tnum _ _ | Tbool | Tnullptr | Tptr _ | Tmember_pointer _ _ => true
    | _ => false
    end.

  Lemma union_member_prim_destroy m :
    union_member_prim m = true ->
    (mut_type m 1$m).1 = (1$m)%cQp /\
    anyR (mut_type m 1$m).2 1$m |-- |={↑pred_ns}=> tblockR (erase_qualifiers m.(mem_type)) 1$m.
  Proof.
    rewrite /union_member_prim. destruct m as [nm ty mu ini lay]; simpl.
    destruct ty; try done; intros _; split; try done;
      first [exact (implicit_destruct_int _ _) | exact implicit_destruct_bool
            | exact implicit_destruct_nullptr | exact (implicit_destruct_ptr _)
            | exact (implicit_destruct_member_pointer _ _)].
  Qed.

  (** A union whose members all have a scalar type, as [union_member_prim],
  is a union object with no active member, whichever member is active. *)
  Lemma anyR_union_forget_prim cls un :
    glob_def σ cls = Some (Gunion un) ->
    List.Forall (fun m => union_member_prim m = true) un.(u_fields) ->
    anyR (Tnamed cls) 1$m |-- |={↑pred_ns}=> unionR cls 1$m None.
  Proof.
    intros Hg Hall. apply (anyR_union_forget cls un Hg).
    intros i m Hf. apply union_member_prim_destroy.
    eapply Forall_lookup_1 in Hall; eauto.
  Qed.

  (** [union_member_aligned cls ty]: the alignment of [ty] divides the
  alignment of the union [cls]. Then a member of type [ty] at offset [0] of
  an object of type [cls] is aligned. *)
  Definition union_member_aligned (cls : globname) (ty : type) : Prop :=
    exists am au : N,
      align_of ty = Some am /\ align_of (Tnamed cls) = Some au /\ (am | au)%N.

  (** [type_ptr] of a member of a union follows from [type_ptr] of the union,
  as [type_ptr_o_field_type_ptr] gives it for a field of a structure.
  [type_ptr] is about the address only: the member can have no object (see
  [type_ptr]). The rule needs the conditions that make the address of the
  member a correct address for its type: the type has a size, and its
  alignment divides the alignment of the union ([union_member_aligned]). The
  member is at offset [0], and its storage is inside the storage of the union
  (the layout that cpp2v prints, see [union_forget_member]). As for
  structures, [m] is the first member with the name [f].

  Caution: this gives [type_ptr] at all members of a union at the same time,
  also at members that are not active. Today no rule relates the addresses
  of two members of a union ([eval_o_field] is stated for structures only),
  so the raw bytes of one member cannot be moved to another member with
  [ptr_congP]. A rule that gives [eval_o_field] for union members would make
  such a move possible (a read of an inactive member through its bytes), so
  it must not be added without a check of this axiom. *)
  Axiom type_ptr_o_field_union : forall (p : ptr) (cls : globname) (un : decl.Union)
      (f : field_name) (m : Member),
    glob_def σ cls = Some (Gunion un) ->
    snd <$> list_find (fun m' => m'.(mem_name) = f) un.(u_fields) = Some m ->
    is_Some (size_of σ m.(mem_type)) ->
    union_member_aligned cls m.(mem_type) ->
    type_ptr (Tnamed cls) p |-- type_ptr m.(mem_type) (p ,, _field (Field cls f)).

  (** [wp_union_start cls i m base check R Q] is the start of the lifetime of
  member [i] (declared as [m]) of the union object of type [cls] at [base].
  An operation that can make member [i] the active member uses it: the
  assignment of [class.union.general]/5 ([wp_lval_assign_union] in
  [logic/expr.v]) with [R] equal to [anyR] of the type of the member, and a
  new-expression that creates an object in the storage of the member
  ([wp_new_union_member] in [logic/new_delete.v]) with [R] equal to
  [tblockR] of the type of the member.

  - If the caller already has the resource of member [i] that [Q] needs
    (the member is alive, or for a new-expression, its object has ended and
    the caller has its storage), the union object does not change (first
    branch). [check] is a check that the operation did not do before
    ([emp] for a new-expression, which did the checks when it evaluated its
    operand).
  - Otherwise the union object must have no active member: [unionR cls 1$m
    None] has all the bytes of the union object. The step takes these bytes
    and gives [unionR cls 1$m (Some i)] and [R] at the address of member [i].
    If a different member was active, the caller first ends it and uses
    [union_forget_member].

  The second branch is the reverse of [union_forget_member], with [R] in
  place of [tblockR]. It is not a rule alone: it occurs only as a part of an
  operation that creates the object of the member, and no other rule gives
  this storage to a member that is not alive. It needs:
  - full ownership ([1$m]): the step changes the active member, and
    [unionR_agree] ties the active member of all fractions of a union;
  - the alignment of the member to divide the alignment of the union
    ([union_member_aligned]), because [anyR] and [tblockR] at the member say
    that the member is aligned. cpp2v gives the members of a packed union a
    [Trealigned] type with the alignment that the layout guarantees, so this
    holds for the unions that cpp2v prints;
  - the layout that cpp2v prints: the member is at offset [0], and its
    storage is inside the storage of the union (see [union_forget_member]).

  The fancy update before the second branch lets the caller end the
  previous active member and use [union_forget_member] at this point. It
  adds nothing to the rule: the continuation of an evaluation allows a fancy
  update ([wp_lval_shift], [wp_operand_shift]). *)
  Definition wp_union_start (cls : globname) (i : nat) (m : Member) (base : ptr)
      (check : mpred) (R : Rep) (Q : mpred) : mpred :=
    (check ** Q) \\//
    (|={⊤}=>
     [| union_member_aligned cls (erase_qualifiers m.(mem_type)) |] **
     base |-> unionR cls 1$m None **
     (base |-> unionR cls 1$m (Some i) -*
      base ,, _field (Field cls m.(mem_name)) |-> R -* Q)).

  Lemma wp_union_start_frame cls i m base check R Q Q' :
    (Q -* Q') |-- wp_union_start cls i m base check R Q -* wp_union_start cls i m base check R Q'.
  Proof.
    rewrite /wp_union_start. iIntros "K [[C Q]|W]".
    - iLeft. iFrame "C". by iApply "K".
    - iRight. iMod "W" as "(% & U & W)". iModIntro. iFrame "U". iSplit; first done.
      iIntros "U M". iApply "K". iApply ("W" with "U M").
  Qed.

  (** Empty arrays still carry their element type's alignment. Requiring a
      defined element size also rules out arrays of unsized types. *)
  Lemma tblockR_array_zero t q sz :
    size_of σ t = Some sz ->
    realign_ok t sz = true ->
    tblockR (Tarray t 0) q -|- validR ** aligned_ofR t.
  Proof.
    move=> Hsz Hok. rewrite tblockR_array_unfold Hsz Hok /= _offsetR_sub_0 // right_id comm //.
  Qed.

  (** Splitting retains both byte ownership and validity of the split point. *)
  Lemma blockR_add (n m : N) (q : cQp.t) :
    blockR (n + m) q -|- blockR n q ** .[ Tbyte ! Z.of_N n ] |-> blockR m q.
  Proof.
    rewrite blockR_eq /blockR_def N2Nat.inj_add seq_app big_sepL_app.
    rewrite _offsetR_sep _offsetR_big_sepL _offsetR_sub_sub N2Z.inj_add.
    rewrite Nat.add_0_l -(fmap_add_seq_0 (N.to_nat n)) big_sepL_fmap.
    setoid_rewrite _offsetR_sub_sub. setoid_rewrite Nat2Z.inj_add.
    have Hn : Z.of_nat (N.to_nat n) = Z.of_N n by lia.
    rewrite Hn. iSplit.
    - iIntros "(#E & L & R)".
      destruct (N.to_nat m) as [|k] eqn:Hm.
      + have -> : m = 0%N by lia. rewrite Z.add_0_r. iFrame "E L R".
      + iDestruct "R" as "[R0 R]".
        iEval (rewrite Z.add_0_r) in "R0".
        iDestruct (observe (.[ Tbyte ! Z.of_N n ] |-> validR) with "R0") as "#B".
        simpl. rewrite Z.add_0_r. iFrame "E L R0 R B".
    - iIntros "([_ L] & E & R)". iFrame.
  Qed.

  #[local] Instance blockR_valid_end (n : N) (q : cQp.t) :
    Observe (.[ Tbyte ! Z.of_N n ] |-> validR) (blockR n q).
  Proof. rewrite blockR_eq /blockR_def. apply _. Qed.

  (** Chunks may have size zero; the final validity fact remains necessary. *)
  Lemma blockR_chunks (n : nat) (sz : N) (q : cQp.t) :
    blockR (N.of_nat n * sz) q -|-
    .[ Tbyte ! Z.of_N (N.of_nat n * sz) ] |-> validR **
    [∗ list] i ∈ seq 0 n, .[ Tbyte ! Z.of_N (N.of_nat i * sz) ] |-> blockR sz q.
  Proof.
    induction n as [|n IH].
    - rewrite /= blockR_eq /blockR_def /=. done.
    - have Hsz : (N.of_nat (S n) * sz = N.of_nat n * sz + sz)%N by lia.
      rewrite Hsz blockR_add IH seq_S big_sepL_app /= right_id.
      iSplit.
      + iIntros "([_ L] & R)".
        iDestruct (observe (.[ Tbyte ! Z.of_N (N.of_nat n * sz) ] |->
          .[ Tbyte ! Z.of_N sz ] |-> validR) with "R") as "#E".
        iEval (rewrite _offsetR_sub_sub -N2Z.inj_add) in "E".
        iFrame "L R E".
      + iIntros "(_ & L & R)".
        iDestruct (observe (.[ Tbyte ! Z.of_N (N.of_nat n * sz) ] |-> validR) with "R") as "#E".
        iFrame "L R E".
  Qed.

  (** Whole element sizes preserve alignment between valid byte-offset pointers.
      Alignment alone is vacuous when the source has no virtual address;
      callers retain source validity from storage or containing-array typing. *)
  Lemma aligned_ofR_byte_sub (t : Rtype) (sz i : N) :
    size_of σ t = Some sz ->
    realign_ok t sz = true ->
    aligned_ofR t ** validR
    |-- .[ Tbyte ! Z.of_N (i * sz) ] |-> aligned_ofR t.
  Proof.
    intros Hsz Hok. apply Rep_entails_at => p.
    rewrite !_at_sep !_at_offsetR !_at_validR !aligned_ofR_aligned_ptr_ty.
    pose proof (RealignOk_of_ok σ t sz Hsz Hok) as HR.
    destruct (align_of_size_of' _ _ Hsz) as (al & Hal & Hal0 & Hdvd).
    iIntros "(%Hp & V)".
    destruct (ptr_vaddr (p .[ Tbyte ! Z.of_N (i * sz) ])) as [va'|] eqn:Hva'.
    2: { iPureIntro. exists al. split; first done. by right. }
    have Heval : eval_offset σ (o_sub σ Tbyte (Z.of_N (i * sz))) = Some (Z.of_N (i * sz)).
    { by rewrite (eval_o_sub' (σ:=σ) (ty:=Tbyte) 1 eq_refl) Z.mul_1_l. }
    iDestruct (offset_inv_pinned_ptr_pure _ _ va' p Heval Hva' with "V") as %[Hge Hpva].
    iPureIntro. exists al. split; first done. left. exists va'. split; first done.
    move: Hp => [al2 [Hal2 Hpal]].
    have Halq : al2 = al by congruence. rewrite Halq in Hpal.
    destruct Hpal as [[va [Hva Hdva]]|Hnone]; last by rewrite Hnone in Hpva.
    rewrite Hpva in Hva. injection Hva as Hva. rewrite -Hva in Hdva.
    have Hz : (Z.of_N al | Z.of_N va')%Z.
    { have -> : (Z.of_N va' =
          Z.of_N (Z.to_N (Z.of_N va' - Z.of_N (i * sz))) + Z.of_N (i * sz))%Z
        by rewrite Z2N.id//; lia.
      apply Z.divide_add_r.
      - exact: N2Z_inj_divide.
      - apply N2Z_inj_divide. by apply N.divide_mul_r. }
    have Hpos : (0 < Z.of_N al)%Z by lia.
    have Hnn : (0 <= Z.of_N va')%Z by lia.
    move: (Z2N_inj_divide _ _ Hpos Hnn Hz). by rewrite !N2Z.id.
  Qed.

  (** Decompose an array into individual components. One past the end is
      valid but stores nothing. Keep the base alignment even when there are
      no elements to supply it. *)
  Lemma tblockR_array_better t n q sz :
        size_of σ t = Some sz ->
        realign_ok t sz = true ->
        tblockR (Tarray t n) q
    -|- aligned_ofR t **
        .[ Tbyte ! Z.of_N (n * sz) ] |-> validR **
        [∗list] i ∈ seq 0 (N.to_nat n),
           .[ Tbyte ! Z.of_N (N.of_nat i * sz) ] |-> tblockR t q.
  Proof. move=> Hsz Hok. by rewrite tblockR_array_unfold Hsz Hok. Qed.

End with_Σ.
