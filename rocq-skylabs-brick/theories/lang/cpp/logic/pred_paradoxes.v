(*
 * Copyright (c) 2020 BlueRock Security, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)
(* Demonstrate paradoxes from alluring but incorrect axioms. *)
Require Import skylabs.iris.extra.proofmode.proofmode.
Require Import skylabs.prelude.base.

Require Import skylabs.lang.cpp.semantics.
Require Import skylabs.lang.cpp.logic.pred.
Require Import skylabs.lang.cpp.syntax.

Section with_cpp.
  Context `{Σ : cpp_logic} {σ : genv}.
  (*
  In contrast to [_at_svalidR_field_sub], in [p ,, o_sub σ ty i] the subscript might cancel out after
  normalization. Hence we can give a counterexample to [_at_svalidR_sub_bad]:

  [[
  Axiom _at_validR_sub_bad : ∀ p ty (i : Z),
    (0 <= i)%Z ->
    (p ,, o_sub σ ty i) |-> validR |-- p |-> validR.
  ]]
  Take [p = p_base ,, o_sub σ ty -i], assuming [p_base |-> validR] but not [p |-> validR]:
  that gives [(p ,, o_sub σ ty i) |-> validR] hence [p |-> validR].

  Choosing [p_base = nullptr] gives [False], but we get incorrect results even
  if [p_base] points to the beginning of an array.
  *)
  Let bad_at_validR_sub : mpred :=
    (∀ (p : ptr) (i : Z) ty, [| 0 <= i |]%Z -∗ (p ,, o_sub σ ty i) |-> validR -∗ p |-> validR).

  Lemma not_at_validR_sub_bad (p_base : ptr) i {ty} (Hsz : is_Some (size_of σ ty)) (_ : (0 ≤ i)%Z) :
    let p := p_base ,, o_sub σ ty (-i) in
    bad_at_validR_sub ⊢ p_base |-> validR -∗ (p |-> validR -∗ False) -∗ False.
  Proof.
    iIntros (p) "H #V NV". iApply "NV".
    iApply ("H" $! (p_base ,, o_sub σ ty (-i)) i ty with "[//]").
    by rewrite o_sub_sub Z.add_opp_diag_l offset_ptr_sub_0.
  Qed.

  Lemma not_at_validR_sub_bad' ty (Hsz : is_Some (size_of σ ty)) :
    bad_at_validR_sub ⊢ False.
  Proof.
    iIntros "H".
    iApply (not_at_validR_sub_bad nullptr 1 Hsz with "H"); first done.
    by iApply _at_validR_nullptr.
    by iApply _at__validR_nullptr_sub_false.
  Qed.

  (* The following [Axiom] reflects a generalization of the [faithful] version
     in which arbitrary offsets can be erased down to (appropriately bounded)
     byte offsets. THIS IS UNSOUND.
   *)
  Section type_ptr_object_representation_full_is_unsound.
    Hypothesis type_ptr_obj_repr_full :
      forall (σ : genv) (ty : type) (p : ptr) (o : offset) (i sz : N) (off : Z),
        size_of σ ty = Some sz ->     (* 1) [ty] has some byte-size [sz] *)
        eval_offset σ o = Some off -> (* 2) [o] has some numerical byte-offset value [off] *)
        (off <= i < off + sz)%Z ->     (* 3) by (1) and (2), [sz] is nonzero and [i] is a
                                            byte-offset into the object rooted at [p ,, o]

                                            NOTE: [forall ty, size_of (Tarray ty 0) = Some 0],
                                            but zero-length arrays are not permitted by the
                                            Standard (cf. <https://eel.is/c++draft/dcl.array#def:array,bound>).
                                            NOTE: if support for flexible array members is
                                            ever added, it will need to be carefully
                                            coordinated with these sorts of transport lemmas.
                                      *)
        (* 4) The existence of the "object representation" of an object of type [ty] -
           |  in conjunction with the premises - justifies "lowering" any
           |  [(p ,, o) |-> type_ptrR ty] fact to a family of [(p ,, .[Tbyte ! i]) |-> type_ptrR Tbyte]
           |  facts - where [i] is a byte-offset that "covers" the [sizeof(ty)].
           v *)
        (p ,, o) |-> type_ptrR ty |-- (p ,, .[ Tbyte ! i ]) |-> type_ptrR Tbyte.
    Parameter (q : ptr).
    Let p := q .[ Tushort ! -1000 ].
    Let o := .[ Tushort ! 1000 ].

    Lemma type_ptr_obj_repr_full_bad :
      (p ,, o) |-> type_ptrR Tbyte |-- (p ,, .[ Tuchar ! 2000 ]) |-> type_ptrR Tbyte.
    Proof using type_ptr_obj_repr_full.
      subst p o.
      iIntros "tptr".
      iDestruct (type_ptr_obj_repr_full _ _ _ _ 2000 with "tptr")
        as "tptr_byte"; rewrite ?eval_o_sub; simpl; eauto.
      simpl. lia.
    Qed.
  End type_ptr_object_representation_full_is_unsound.
End with_cpp.
