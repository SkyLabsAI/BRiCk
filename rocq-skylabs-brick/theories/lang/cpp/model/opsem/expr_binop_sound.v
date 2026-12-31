(*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)

(** * Soundness of the rules for binary operators and assignments

Each lemma of this file has the statement of an axiom of [logic/expr.v]
([RULE]). The proof uses the model of the weakest preconditions
([WpModel]). *)

Require Import skylabs.iris.extra.proofmode.proofmode.

Require Import skylabs.lang.cpp.logic.
Require Import skylabs.lang.cpp.model.opsem.sound_base.

Module Type expr_binop_sound_F (Import Mem : OPSEM_MEM) (Import Env : OPSEM_ENV Mem).
Import Env.WPE Env.const Env.builtins Env.cptr Env.destroy Env.initializers Env.call Env.func Env.atomics Env.E Env.S Env.E__newdelete Env.E__bitfield.

#[local] Set Printing Coercions.

(** ** Scalar types *)

(** The machine stores a scalar object at its type without qualifiers. *)
Lemma scalar_type_erased t ty c :
  scalar_type (erase_qualifiers t) = Some (ty, c) ->
  ty = erase_qualifiers t /\ c = false /\
  decompose_type (erase_qualifiers t) = (QM, erase_qualifiers t) /\
  is_value_type (erase_qualifiers t).
Proof.
  rewrite /scalar_type decompose_type_unqual; last exact: is_qualified_erase_qualifiers.
  rewrite erase_qualifiers_idemp /=.
  destruct (erase_qualifiers t) => //=; case=> <- <-; done.
Qed.

Lemma scalar_type_unrealign t ty c :
  scalar_type (erase_qualifiers t) = Some (ty, c) ->
  unrealign_head (erase_qualifiers t) = erase_qualifiers t.
Proof.
  rewrite /scalar_type decompose_type_unqual; last exact: is_qualified_erase_qualifiers.
  rewrite /=. by destruct (erase_qualifiers t).
Qed.

(** ** Arithmetic types without enumerations *)

Lemma arith_type_nonptr t : arith_type t -> nonptr_prim_type t.
Proof. rewrite /arith_type /nonptr_prim_type. by case: (drop_qualifiers t). Qed.

Lemma is_ptr_type_drop t : is_ptr_type t -> exists t', drop_qualifiers t = Tptr t'.
Proof. rewrite /is_ptr_type. case: (drop_qualifiers t) => //. by eauto. Qed.

Lemma is_ptr_type_pointer t : is_ptr_type t -> is_pointer t = true /\ is_arithmetic t = false.
Proof. rewrite /is_ptr_type /is_pointer /is_arithmetic. by case: (drop_qualifiers t). Qed.

Lemma arith_type_pointer t : arith_type t -> is_pointer t = false /\ is_arithmetic t = true.
Proof. rewrite /arith_type /is_pointer /is_arithmetic. by case: (drop_qualifiers t). Qed.

Lemma arith_type_erase t : arith_type t -> arith_type (erase_qualifiers t).
Proof.
  rewrite /arith_type -(erase_drop_qualifiers t).
  case: (drop_qualifiers t) => //= *; by rewrite drop_qualifiers_idemp.
Qed.

Section arith.
  Context {σ : genv}.

  Lemma arith_type_representation tu t :
    arith_type t -> representation_type tu t = drop_qualifiers t.
  Proof. rewrite /arith_type /representation_type. by case: (drop_qualifiers t). Qed.

  Lemma enum_conv_ok_arith tu from to v : arith_type to -> enum_conv_ok tu from to v.
  Proof. rewrite /arith_type /enum_conv_ok. by case: (drop_qualifiers to). Qed.

  Lemma promote_integral_sub_module tu tu' t :
    sub_module tu tu' -> arith_type t -> promote_integral tu' t = promote_integral tu t.
  Proof.
    move=> Hsub Ht. rewrite /promote_integral (abi_compat _ _ Hsub).
    by rewrite !arith_type_representation.
  Qed.

  Lemma convert_type_op_sub_module tu tu' o t1 t2 :
    sub_module tu tu' -> arith_type t1 -> arith_type t2 ->
    convert_type_op tu' o t1 t2 = convert_type_op tu o t1 t2.
  Proof.
    move=> Hsub H1 H2. rewrite /convert_type_op /usual_float_arith.
    by rewrite ?(abi_compat _ _ Hsub) !(promote_integral_sub_module tu tu').
  Qed.

  Lemma convert_type_op_ptr_sub_module tu tu' o t1 t2 :
    sub_module tu tu' -> is_ptr_type t1 -> arith_type t2 ->
    convert_type_op tu' o t1 t2 = convert_type_op tu o t1 t2.
  Proof.
    move=> Hsub /is_ptr_type_pointer [Hp1 Ha1] /[dup] H2 /arith_type_pointer [Hp2 Ha2].
    rewrite /convert_type_op Hp1 Hp2 Ha2 /=.
    by rewrite (promote_integral_sub_module tu tu' t2).
  Qed.

  (** A conversion between two pointer types that are equal up to qualifiers
      is the identity. *)
  Lemma convert_ptr_id tu from to v v' :
    is_ptr_type from -> erase_qualifiers from = erase_qualifiers to ->
    convert tu from to v v' -> v' = v.
  Proof.
    move=> /is_ptr_type_pointer [Hp _] He. rewrite /convert Hp bool_decide_true //=.
    by move=> [_ [_ ->]].
  Qed.

  (** The conversions of [semantics/cast.v] depend on the unit only through
      [representation_type] and [language_version] (as in
      [expr_cast_sound.v]). [not_enum] is in [sound_base.v]. *)

  Lemma representation_type_sub tu tu' ty :
    sub_module tu tu' -> not_enum (representation_type tu ty) ->
    representation_type tu' ty = representation_type tu ty.
  Proof.
    rewrite /representation_type /underlying_type => Hsub Hne.
    destruct (drop_qualifiers ty) eqn:Hd; try done.
    case Hl: (tu.(types) !! gn) => [g|]; last by case: (Hne gn); rewrite Hl.
    destruct g; try by case: (Hne gn); rewrite Hl.
    by have [? ->] := sub_module_preserves_genum _ _ _ _ _ _ Hsub Hl.
  Qed.

  Lemma conv_int_sub tu tu' from to v v' :
    sub_module tu tu' -> conv_int tu from to v v' -> conv_int tu' from to v v'.
  Proof.
    move=> Hsub Hc.
    have Hf : not_enum (representation_type tu from).
    { move: Hc => [_ H] nm Heq. by rewrite Heq in H. }
    have Ht : not_enum (representation_type tu to).
    { move: Hc => [_ H] nm Heq. rewrite Heq in H. by destruct (representation_type tu from). }
    move: Hc. rewrite /conv_int (representation_type_sub tu tu' from) //.
    rewrite (representation_type_sub tu tu' to) //.
    by rewrite /language_version (abi_compat _ _ Hsub).
  Qed.

  Lemma conv_float_sub tu tu' from to v v' :
    sub_module tu tu' -> conv_float tu from to v v' -> conv_float tu' from to v v'.
  Proof.
    move=> Hsub Hc.
    have Hf : not_enum (representation_type tu from).
    { move: Hc => [_ H] nm Heq. by rewrite Heq in H. }
    have Ht : not_enum (representation_type tu to).
    { move: Hc => [_ H] nm Heq. rewrite Heq in H. by destruct (representation_type tu from). }
    move: Hc. rewrite /conv_float (representation_type_sub tu tu' from) //.
    by rewrite (representation_type_sub tu tu' to).
  Qed.

  (** [conv_int] and [conv_float] do not both hold. *)
  Lemma conv_int_float_disjoint tu from to v1 v2 v1' v2' :
    conv_int tu from to v1 v1' -> conv_float tu from to v2 v2' -> False.
  Proof.
    move=> [_ Hi] [_ Hf]. move: Hi Hf.
    destruct (representation_type tu from) => //=;
      destruct (representation_type tu to) => //=.
  Qed.

  (** A conversion to an arithmetic type is [conv_int] or [conv_float]. *)
  Lemma convert_arith tu from to v v' :
    arith_type to -> convert tu from to v v' ->
    conv_int tu from to v v' \/ conv_float tu from to v v'.
  Proof.
    move=> Ha. rewrite /convert.
    case Hp: (is_pointer from) => /=.
    - case: bool_decide_reflect => He /=; last by case: (is_arithmetic from && _).
      exfalso. move: Hp Ha He. rewrite /is_pointer /arith_type.
      rewrite -(erase_drop_qualifiers from) -(erase_drop_qualifiers to).
      destruct (drop_qualifiers to) => //; destruct (drop_qualifiers from) => //.
    - by case: (is_arithmetic from && _).
  Qed.

  (** The results of the conversions are not raw. *)
  Lemma conv_int_not_raw tu from to v v' :
    tu ⊧ σ -> conv_int tu from to v v' -> ~~ is_raw v'.
  Proof.
    move=> Hmod Hc. have Hty := proj1 Hc.
    have Hrep : has_type_prop v (representation_type tu from) by exact: has_type_prop_representation_type.
    move: Hc => [_]. move: Hrep.
    destruct (representation_type tu from) eqn:Hf => //=;
      destruct (representation_type tu to) => //=;
      repeat case_match => //; intros; subst => //.
    - move: b => [/has_int_type' [[z [-> _]]|[r [_ ?]]] ->] //.
    - by move: Hrep => /has_type_prop_bool [b ->].
  Qed.

  Lemma conv_float_not_raw tu from to v v' :
    conv_float tu from to v v' -> ~~ is_raw v'.
  Proof.
    rewrite /conv_float /Vfloat_of_int.
    move=> [_]. destruct (representation_type tu from) => //=;
      destruct (representation_type tu to) => //=; repeat case_match; naive_solver.
  Qed.
End arith.

Section arith2.
  Context {σ : genv}.

  (** A conversion to an arithmetic type gives a value of that type that is
      not raw. *)
  Lemma convert_arith_typed tu from to v v' :
    tu ⊧ σ -> arith_type to -> convert tu from to v v' ->
    has_type_prop v' to /\ ~~ is_raw v'.
  Proof.
    move=> Hmod Ha /(convert_arith _ _ _ _ _ Ha) [Hc|Hc]; split.
    - by eapply conv_int_well_typed.
    - exact: conv_int_not_raw.
    - by eapply conv_float_well_typed.
    - exact: conv_float_not_raw.
  Qed.
End arith2.

(** ** Machine relations *)

Section machine.
  Context {σ : genv} {MM : MachineMem}.

  Lemma m_convert_det {MD : MachineDet} tu from to w v1 v2 :
    m_convert σ tu from to w v1 -> m_convert σ tu from to w v2 -> v1 = v2.
  Proof.
    move=> [H1|H1] [H2|H2].
    - exact: m_integral_det H1 H2.
    - case: H1 => [? [_ [_ Hi]]]. case: H2 => [? [_ [Hf _]]].
      case: (conv_int_float_disjoint _ _ _ _ _ _ _ Hi Hf).
    - case: H2 => [? [_ [_ Hi]]]. case: H1 => [? [_ [Hf _]]].
      case: (conv_int_float_disjoint _ _ _ _ _ _ _ Hi Hf).
    - exact: m_float_det H1 H2.
  Qed.

  Lemma m_arith_det {MD : MachineDet} m tu o from tl tr resT to w1 w2 v1 v2 :
    m_arith σ m tu o from tl tr resT to w1 w2 v1 ->
    m_arith σ m tu o from tl tr resT to w1 w2 v2 -> v1 = v2.
  Proof.
    move=> [c1 [r1 [Hc1 [Hb1 Hr1]]]] [c2 [r2 [Hc2 [Hb2 Hr2]]]].
    have E1 : c1 = c2 by exact: m_convert_det Hc1 Hc2.
    subst c2.
    have E2 : r1 = r2 by exact: m_binop_det Hb1 Hb2.
    subst r2.
    exact: m_convert_det Hr1 Hr2.
  Qed.

  Lemma convert_m_convert tu tu' from to v w v' :
    sub_module tu tu' -> arith_type to -> val_related from v w ->
    convert tu from to v v' -> m_convert σ tu' from to w v'.
  Proof.
    move=> Hsub Ha Hw /(convert_arith _ _ _ _ _ Ha) [Hc|Hc].
    - left. exists v. split_and!; [done|exact: enum_conv_ok_arith|exact: conv_int_sub Hc].
    - right. exists v. split_and!; [done|exact: conv_float_sub Hc|exact: enum_conv_ok_arith].
  Qed.

  Lemma conv_int_m_convert tu tu' from to v w v' :
    sub_module tu tu' -> arith_type to -> val_related from v w ->
    conv_int tu from to v v' -> m_convert σ tu' from to w v'.
  Proof.
    move=> Hsub Ha Hw Hc. left. exists v.
    split_and!; [done|exact: enum_conv_ok_arith|exact: conv_int_sub Hc].
  Qed.

  (** The cases of [plan_assign_op]: a loop, or the evaluation of the
      operands. *)
  Lemma plan_assign_op_cases tu tu' ρ o l r ty K :
    sub_module tu tu' ->
    plan_assign_op tu' ρ o l r ty K = Aloop \/
    (exists oo c tl tr resT,
      to_operator_equal o = Some oo /\
      scalar_type (erase_qualifiers ty) = Some (erase_qualifiers ty, c) /\
      convert_type_op tu o (unrealign_head (type_of l)) (type_of r) = Some (tl, tr, resT) /\
      arith_type (unrealign_head (type_of l)) /\ arith_type tl /\
      arith_type (unrealign_head ty) /\
      erase_qualifiers (unrealign_head (type_of l)) = erase_qualifiers ty /\
      erase_qualifiers (unrealign_head ty) = erase_qualifiers ty /\
      plan_assign_op tu' ρ o l r ty K =
        plan2 (evaluation_order.order_of (language_version tu) oo)
          (Feval VCl tu' ρ l) (Feval VCo tu' ρ r)
          (Oassign_op tu' o (erase_qualifiers ty) (unrealign_head (type_of l))
             tl tr resT (unrealign_head ty)) K) \/
    (exists oo c tr,
      to_operator_equal o = Some oo /\
      scalar_type (erase_qualifiers ty) = Some (erase_qualifiers ty, c) /\
      convert_type_op tu o (unrealign_head (type_of l)) (type_of r) =
        Some (unrealign_head (type_of l), tr, unrealign_head (type_of l)) /\
      is_ptr_type (unrealign_head (type_of l)) /\
      erase_qualifiers (unrealign_head (type_of l)) = erase_qualifiers ty /\
      erase_qualifiers (unrealign_head ty) = erase_qualifiers ty /\
      plan_assign_op tu' ρ o l r ty K =
        plan2 (evaluation_order.order_of (language_version tu) oo)
          (Feval VCl tu' ρ l) (Feval VCo tu' ρ r)
          (Oassign_ptr tu' o (erase_qualifiers ty) (unrealign_head (type_of l)) tr) K).
  Proof.
    move=> Hsub. rewrite /plan_assign_op.
    case Hpf: (is_ptr_type (unrealign_head (type_of l))).
    { case Ho: (to_operator_equal o) => [oo|]; last by left.
      case Hs: (scalar_type _) => [[sty c]|]; last by left.
      have [? [? _]] := scalar_type_erased _ _ _ Hs; subst sty c.
      case Har: (arith_type (type_of r));
        last by left; case: (convert_type_op _ _ _ _) => [[[??]?]|].
      rewrite (convert_type_op_ptr_sub_module tu tu') //; last by apply Is_true_true.
      case Hc: (convert_type_op _ _ _ _) => [[[tl tr] resT]|]; last by left.
      rewrite /=.
      case Hg: (bool_decide (tl = unrealign_head (type_of l)) &&
                bool_decide (resT = unrealign_head (type_of l)) &&
                bool_decide (erase_qualifiers (unrealign_head (type_of l)) = erase_qualifiers ty) &&
                bool_decide (erase_qualifiers (unrealign_head ty) = erase_qualifiers ty));
        last by left.
      right; right.
      move: Hg => /andb_true_iff [/andb_true_iff [/andb_true_iff [H1 H2] He1] He2].
      move: H1 H2 => /bool_decide_eq_true_1 ? /bool_decide_eq_true_1 ?; subst tl resT.
      exists oo, false, tr. split_and!; try done.
      all: try by apply Is_true_true.
      all: try exact: bool_decide_eq_true_1.
      by rewrite /language_version (abi_compat _ _ Hsub). }
    case Ho: (to_operator_equal o) => [oo|]; last by left.
    case Hs: (scalar_type _) => [[sty c]|]; last by left.
    have [? [? _]] := scalar_type_erased _ _ _ Hs; subst sty c.
    case Ha: (arith_type (unrealign_head (type_of l)) && arith_type (type_of r));
      last by left; case: (convert_type_op _ _ _ _) => [[[??]?]|] //; rewrite Ha.
    move: (Ha) => /andb_true_iff [/Is_true_true Hf /Is_true_true Hr].
    rewrite (convert_type_op_sub_module tu tu') //.
    case Hc: (convert_type_op _ _ _ _) => [[[tl tr] resT]|]; last by left.
    rewrite /=.
    case Hg: (arith_type tl && arith_type (unrealign_head ty) &&
              bool_decide (erase_qualifiers (unrealign_head (type_of l)) = erase_qualifiers ty) &&
              bool_decide (erase_qualifiers (unrealign_head ty) = erase_qualifiers ty));
      last by left.
    right; left. move: Hg => /andb_true_iff [/andb_true_iff [/andb_true_iff [Htl Hto] He1] He2].
    exists oo, false, tl, tr, resT. split_and!; try done.
    all: try by apply Is_true_true.
    all: try exact: bool_decide_eq_true_1.
    by rewrite /language_version (abi_compat _ _ Hsub).
  Qed.

  (** The cases of [plan_incdec]. *)
  Lemma plan_incdec_cases tu tu' ρ o e pre K :
    sub_module tu tu' ->
    plan_incdec tu' ρ o e pre K = Aloop \/
    (exists ity,
      scalar_type (erase_qualifiers (type_of e)) = Some (erase_qualifiers (type_of e), false) /\
      unrealign_head (erase_qualifiers (type_of e)) = erase_qualifiers (type_of e) /\
      promote_integral tu (erase_qualifiers (type_of e)) = Some ity /\
      arith_type (erase_qualifiers (type_of e)) /\ arith_type ity /\
      plan_incdec tu' ρ o e pre K =
        Atau (Feval VCl tu' ρ e,
              KFincdec tu' o (erase_qualifiers (type_of e)) (erase_qualifiers (type_of e))
                ity pre :: K)) \/
    (scalar_type (erase_qualifiers (type_of e)) = Some (erase_qualifiers (type_of e), false) /\
     unrealign_head (erase_qualifiers (type_of e)) = erase_qualifiers (type_of e) /\
     is_ptr_type (erase_qualifiers (type_of e)) /\
     plan_incdec tu' ρ o e pre K =
       Atau (Feval VCl tu' ρ e, KFincdec_ptr tu' o (erase_qualifiers (type_of e)) pre :: K)).
  Proof.
    move=> Hsub. rewrite /plan_incdec.
    case Hs: (scalar_type _) => [[sty c]|]; last by left; case: (is_ptr_type _).
    have [? [? _]] := scalar_type_erased _ _ _ Hs; subst sty c.
    have Hu := scalar_type_unrealign _ _ _ Hs. rewrite Hu.
    case Hptr: (is_ptr_type (erase_qualifiers (type_of e))).
    { right; right. split_and!; try done. all: by apply Is_true_true. }
    case Ha: (arith_type (erase_qualifiers (type_of e)));
      last by left; case: (promote_integral _ _) => [?|] //; rewrite Ha.
    have Ha' : arith_type (erase_qualifiers (type_of e)) by apply Is_true_true.
    rewrite (promote_integral_sub_module tu tu') //.
    case Hp: (promote_integral _ _) => [ity|]; last by left.
    case Hi: (arith_type ity); last by left.
    right; left. exists ity. split_and!; try done; by apply Is_true_true.
  Qed.
End machine.

Section with_cpp.
  Context {thread_info : biIndex} {Σ : gFunctors} {CL : cpp_logic thread_info Σ}.
  Context {σ : genv}.

  (** The statement of the axiom [ax] of BRiCk. *)
  #[local] Notation RULE ax :=
    ltac:(let T := type of (ax thread_info Σ CL σ) in exact T) (only parsing).

  Lemma language_version_sub tu tu' :
    sub_module tu tu' -> language_version tu' = language_version tu.
  Proof. move=> Hsub. by rewrite /language_version (abi_compat _ _ Hsub). Qed.

  (** ** Binary operators *)

  (** TODO(discrepancy): the proofs of pointer results use the class
      [OperatorPtr] ([eval_binop_pure_nonptr]): a pure operation does not
      give a pointer result. BRiCk does not have this axiom. No axiom of
      [eval_binop_pure] has a pointer result, but the interface does not
      exclude one, and [eval_binop_pure_well_typed] gives only
      [has_type_prop v3 ty3]. For [Tptr ty] that does not give [valid_ptr]
      and the alignment that [has_type] ([has_type_ptr']) and [mwp_store]
      need. Smallest fix to BRiCk: the axiom [eval_binop_pure_nonptr] (or
      [eval_binop_pure_well_typed] with [has_type] for pointer results).
      With [OperatorPtr], the machine supports pointer results of [Ebinop]
      ([static_ok] accepts [is_ptr_type ty]), [p += n] and [p -= n] with an
      arithmetic [n] ([Oassign_ptr]), and [++p], [--p], [p++] and [p--]
      ([KFincdec_ptr]). For the impure case, [eval_binop_impure_well_typed]
      gives [has_type v3 ty3].
      The machine still loops (the rules hold vacuously) on: a result of a
      type that is not a primitive non-pointer type or a pointer type (for
      example [Tnullptr]); a compound assignment with an enumeration operand
      or with a pointer object and an operand that is not arithmetic; an
      increment of a type without an integral promotion (for
      example a floating-point type); an object of a [Trealigned] type. *)

  Lemma wp_operand_binop : RULE (@E_rules.wp_operand_binop).
  Proof.
    intros tu ρ o oo e1 e2 ty Q Hoo. rewrite wp_operand_unseal.
    iIntros "H" (tu' Hsub) "#M". iIntros (K Φ) "HK".
    destruct (static_ok VCo (Ebinop o e1 e2 ty)) eqn:Hok;
      last by iApply mwp_loop; rewrite /= Hok.
    move: (Hok); rewrite /static_ok => /andb_true_iff [/Is_true_true Hty /Is_true_true Hnp].
    iDestruct (denoteModule_weaken with "M") as "#Mtu"; first done.
    iDestruct (observe [| tu ⊧ σ |] with "Mtu") as %Hmod.
    iApply (eval2_sound with "M H"); [exact: mrun_operand|exact: mrun_operand| |].
    { by rewrite /= Hok Hoo (language_version_sub _ _ Hsub). }
    iIntros (v1 v2 r1 r2 free) "[#T1 %H1] [#T2 %H2] H".
    destruct H1 as (w1 & f1 & -> & Hw1). destruct H2 as (w2 & f2 & -> & Hw2).
    iDestruct "H" as (v') "H".
    iAssert (has_type v' (type_of (Ebinop o e1 e2 ty))) as "#Tv".
    { iApply (has_type_ty_eq _ ty); first done.
      move: Hnp => /Is_true_true /orb_true_iff [Hnp|Hptr].
      - iDestruct "H" as "[[E _] _]".
        iDestruct (eval_binop_well_typed with "E") as %(_ & _ & Hv').
        iApply has_type_prop_has_type_noptr; first by apply Is_true_true.
        iPureIntro. by apply has_type_prop_drop_qualifiers.
      - move: Hptr. rewrite /is_ptr_type.
        destruct (drop_qualifiers ty) eqn:Hd => // _.
        iDestruct "H" as "[[[%Hp | E] _] _]".
        + exfalso. apply: (eval_binop_pure_nonptr _ _ _ _ _ _ _ _ _ _ Hp).
          by rewrite ?drop_qualifiers_idemp ?Hd.
        + iDestruct (eval_binop_impure_well_typed with "E") as "(_ & _ & T)".
          by rewrite (has_type_ty_eq _ _ _ (ty_eq_drop_r ty)) Hd. }
    iAssert (has_type v' ty) as "#Ty"; first by iApply (has_type_ty_eq _ _ _ Hty).
    iDestruct (has_type_has_type_prop with "Ty") as %Hv'.
    have Hv'd : has_type_prop v' (drop_qualifiers ty)
      by exact: (proj1 (has_type_prop_drop_qualifiers _ _) Hv').
    iApply (mwp_mem _ _ (Fret (Rval v' free), KFany_nan (drop_qualifiers ty) :: K));
      first done.
    iSplit.
    - iIntros (m) "Hm". iDestruct "H" as "[[E _] _]".
      iAssert [| m_binop σ m tu' o (drop_qualifiers (type_of e1))
                   (drop_qualifiers (type_of e2)) (drop_qualifiers ty) w1 w2 v' |]%I
        as %Hb.
      { iExists v1, v2. iSplit; first by rewrite -val_related_drop.
        iSplit; first by rewrite -val_related_drop.
        iDestruct "E" as "[%Hp | E]".
        - iLeft. iPureIntro. exact: eval_binop_pure_mono Hp.
        - iRight. iApply (mem_interp_binop with "Hm E"). done. }
      iPureIntro. split; first by eauto.
      move=> c' [v'' [Hv'' ->]]. by rewrite (m_binop_det _ _ _ _ _ _ _ _ _ _ _ Hv'' Hb).
    - iDestruct "H" as "[_ Q]". iNext.
      iApply (any_nan_sound _ _ _ _ _ Hv'd).
      iIntros "!>" (v'' Hn Hv''). iApply ("HK" with "[] [Q]"); [|by iApply "Q"|done].
      iApply (has_type_ty_eq _ _ _ Hty).
      iApply (float_result_has_type ty v' v''); [done| |done|done].
      exact: (proj2 (has_type_prop_drop_qualifiers _ _) Hv'').
  Qed.

  (** ** Assignment *)

  (** [anyR] of a scalar type without qualifiers is a points-to predicate. *)
  Lemma _at_anyR_scalar (p : ptr) t ty c q :
    scalar_type (erase_qualifiers t) = Some (ty, c) ->
    p |-> anyR (erase_qualifiers t) q ⊢ ∃ v, p |-> tptstoR (erase_qualifiers t) q v.
  Proof.
    move=> /scalar_type_erased [_ [_ [Hdec Hval]]].
    rewrite anyR_tptstoR_val // Hdec /= qualify_mut erase_qualifiers_idemp _at_exists.
    f_equiv=> v.
  Qed.

  Lemma wp_lval_assign : RULE (@E_rules.wp_lval_assign).
  Proof.
    intros tu ρ ty l r Q. rewrite wp_lval_unseal wp_operand_unseal /wp_lval_m.
    iIntros "H" (tu' Hsub) "#M". iIntros (K Φ) "HK".
    destruct (static_ok VCl (Eassign l r ty)) eqn:Hok;
      last by iApply mwp_loop; rewrite /= Hok.
    have Hty : ty_eq (type_of (Eassign l r ty)) (type_of l) by apply Is_true_true.
    destruct (bool_decide (erase_qualifiers (type_of r) = erase_qualifiers ty)) eqn:Hr;
      last by iApply mwp_loop; rewrite /= Hok Hr.
    move: Hr => /bool_decide_eq_true Hr.
    iApply (eval2_sound with "M H"); [exact: mrun_glval|exact: mrun_operand| |].
    { by rewrite /= Hok bool_decide_true // (language_version_sub _ _ Hsub). }
    iIntros (la rv r1 r2 free) "[#T1 %H1] [#T2 %H2] [A HQ]".
    destruct H1 as (f1 & ->). destruct H2 as (w & f2 & -> & Hw).
    destruct (scalar_type (erase_qualifiers ty)) as [[ty' c]|] eqn:Hs;
      last by iApply mwp_loop; rewrite /= Hs.
    iDestruct (_at_anyR_scalar with "A") as (v0) "A"; first done.
    move: (Hs) => /scalar_type_erased [? [? _]]; subst.
    iApply (mwp_store _ _ _ _ _ _ v0 rv with "[] A").
    { by rewrite /= Hs. }
    { by rewrite -Hr -val_related_erase. }
    { iApply (has_type_ty_eq _ (type_of r)); last iExact "T2".
      apply bool_decide_pack. by rewrite erase_qualifiers_idemp Hr. }
    iIntros "!> A". iApply ("HK" with "[] [HQ A]").
    - rewrite (reference_to_ty_eq _ _ _ Hty). iExact "T1".
    - iApply "HQ". done.
  Qed.

  (** ** Compound assignment *)

  (** A loaded value of a well-typed object is not indeterminate. *)
  Lemma init_checked_defined ty v w :
    has_type_prop v ty -> val_related ty v w ->
    init_checked ty && bool_decide (w = Vundef) = false.
  Proof.
    move=> Hp Hw. destruct (init_checked ty) eqn:Hi => //=.
    rewrite bool_decide_false //. apply: init_checked_not_undef Hp Hw. by rewrite Hi.
  Qed.

  Lemma arith_type_is_arithmetic t : arith_type t -> is_arithmetic t.
  Proof. rewrite /arith_type /is_arithmetic. by case: (drop_qualifiers t). Qed.

  (** The facts of the logic for the object of a compound assignment or of an
      increment. *)
  Lemma _at_primR_load (p : ptr) ty v :
    p |-> primR ty (cQp.mut 1) v ⊢
    ∃ v', [| val_related ty v v' |] ∗ p |-> tptstoR ty (cQp.mut 1) v'.
  Proof.
    rewrite _at_primR. iIntros "(_ & _ & P)".
    iDestruct (_at_tptsto_fuzzyR with "P") as (v') "[% P]".
    iExists v'. by iFrame.
  Qed.

  Lemma _at_primR_store (p : ptr) ty v :
    ~~ is_raw v -> has_type v ty -∗ p |-> tptstoR ty (cQp.mut 1) v -∗
    p |-> primR ty (cQp.mut 1) v.
  Proof.
    iIntros (Hraw) "#T P". rewrite _at_primR. iSplit; first done. iFrame "T".
    rewrite _at_tptsto_fuzzyR. iExists v. iFrame.
    iPureIntro. constructor.
  Qed.

  (** ** Operations with a pointer result *)

  (** The result of an operation with a pointer type is well typed. The pure
      case is not possible ([OperatorPtr]). *)
  Lemma eval_binop_ptr_has_type tu o t1 t2 t v1 v2 v :
    is_ptr_type t -> eval_binop tu o t1 t2 t v1 v2 v ⊢ has_type v t.
  Proof.
    move=> /is_ptr_type_drop [t' Hd]. iIntros "[%Hp | E]".
    - exfalso. exact: eval_binop_pure_nonptr Hp Hd.
    - by iDestruct (eval_binop_impure_well_typed with "E") as "(_ & _ & $)".
  Qed.

  Lemma ptr_type_not_raw t v : is_ptr_type t -> has_type_prop v t -> ~~ is_raw v.
  Proof.
    move=> /is_ptr_type_drop [t' Hd].
    by rewrite has_type_prop_drop_qualifiers Hd => /has_type_prop_pointer [p ->].
  Qed.

  (** The step of the frame [KFbinop1]. *)
  Lemma binop1_sound tu tu' o t1 t2 t v1 v2 v w1 w2 f K Φ :
    sub_module tu tu' -> val_related t1 v1 w1 -> val_related t2 v2 w2 ->
    eval_binop tu o t1 t2 t v1 v2 v ∧ ▷ WPm (Fret (Rval v 1), K) Φ -∗
    WPm (Fret (Rval w1 f), KFbinop1 tu' o t1 t2 t w2 :: K) Φ.
  Proof.
    iIntros (Hsub Hw1 Hw2) "H".
    iApply (mwp_mem _ _ (Fret (Rval v 1), K)); first done.
    iSplit; last by iDestruct "H" as "[_ $]".
    iIntros (m) "Hm". iDestruct "H" as "[E _]".
    iAssert [| m_binop σ m tu' o t1 t2 t w1 w2 v |]%I as %Hb.
    { iExists v1, v2. iSplit; first done. iSplit; first done.
      iDestruct "E" as "[%Hpb | E]".
      - iLeft. iPureIntro. exact: eval_binop_pure_mono Hpb.
      - iRight. iApply (mem_interp_binop with "Hm E"). done. }
    iPureIntro. split; first by eauto.
    move=> c' [v'' [Hv'' ->]]. by rewrite (m_binop_det _ _ _ _ _ _ _ _ _ _ _ Hv'' Hb).
  Qed.

  Lemma wp_lval_bop_assign : RULE (@E_rules.wp_lval_bop_assign).
  Proof.
    intros tu ρ ty o oo l r Q Hoo. rewrite wp_lval_unseal wp_operand_unseal /wp_lval_m.
    iIntros "H" (tu' Hsub) "#M". iIntros (K Φ) "HK".
    destruct (static_ok VCl (Eassign_op o l r ty)) eqn:Hok;
      last by iApply mwp_loop; rewrite /= Hok.
    have Hty : ty_eq (type_of (Eassign_op o l r ty)) (type_of l) by apply Is_true_true.
    iDestruct (denoteModule_weaken with "M") as "#Mtu"; first done.
    iDestruct (observe [| tu ⊧ σ |] with "Mtu") as %Hmod.
    destruct (plan_assign_op_cases tu tu' ρ o l r ty K Hsub) as
      [Hp | [(oo' & c & tl & tr & resT & Hoo' & Hs & Hc & Hf & Htl & Hto & He1 & He2 & Hp)
          | (oo' & c & tr & Hoo' & Hs & Hc & Hptr & He1 & He2 & Hp)]].
    { iApply mwp_loop. by rewrite /= Hok Hp. }
    2:{ (* A pointer object: the conversions are the identity. *)
      move: Hoo'. rewrite Hoo => -[?]; subst oo'.
      rewrite Hc.
      iApply (eval2_sound with "M H"); [exact: mrun_glval|exact: mrun_operand| |].
      { by rewrite /= Hok Hp. }
      iIntros (la rv r1 r2 free) "[#T1 %H1] [#T2 %H2] H".
      destruct H1 as (f1 & ->). destruct H2 as (w2 & f2 & -> & Hw2).
      iDestruct "H" as (lv clv resv storedv) "H".
      iAssert [| convert tu (unrealign_head (type_of l)) (unrealign_head (type_of l)) lv clv /\
                 tr = type_of r /\
                 convert tu (unrealign_head (type_of l)) (unrealign_head ty) resv storedv |]%I
        as %(Hc1 & -> & Hc2).
      { iDestruct "H" as "[(%Hc1 & %Htr & _ & %Hc2 & _) _]". done. }
      have ? := convert_ptr_id _ _ _ _ _ Hptr eq_refl Hc1; subst clv.
      have ? := convert_ptr_id _ _ _ _ _ Hptr (eq_trans He1 (eq_sym He2)) Hc2; subst storedv.
      iAssert (has_type resv (unrealign_head (type_of l))) as "#Tf".
      { iDestruct "H" as "[(_ & _ & E & _) _]".
        by iApply (eval_binop_ptr_has_type _ _ _ _ _ _ _ _ Hptr with "E"). }
      iDestruct (has_type_has_type_prop with "Tf") as %Hfp.
      have Hraw := ptr_type_not_raw _ _ Hptr Hfp.
      iAssert (has_type resv (erase_qualifiers ty)) as "#Ts".
      { iApply (has_type_ty_eq _ (unrealign_head (type_of l))); last iExact "Tf".
        apply bool_decide_pack. by rewrite erase_qualifiers_idemp He1. }
      iApply (mwp_load _ _ _ _ lv); first done.
      iSplit.
      { iDestruct "H" as "[_ H]". iDestruct ("H" $! resv with "[//]") as "[P _]".
        iDestruct (_at_primR_load with "P") as (v') "[% P]".
        iExists _, v'. by iFrame. }
      iAssert (has_type lv (erase_qualifiers ty)) as "#Tl".
      { iDestruct "H" as "[_ H]". iDestruct ("H" $! resv with "[//]") as "[P _]".
        rewrite _at_primR. by iDestruct "P" as "(_ & $ & _)". }
      iDestruct (has_type_has_type_prop with "Tl") as %Hlp.
      iIntros "!>" (w1 Hw1).
      rewrite (init_checked_defined _ lv w1) //.
      iApply (binop1_sound tu tu' _ _ _ _ lv rv resv); [done| |done|].
      { apply val_related_erase. by rewrite He1. }
      iSplit; first by iDestruct "H" as "[(_ & _ & $ & _) _]".
      iNext. iDestruct "H" as "[_ H]". iDestruct ("H" $! resv with "[//]") as "[P HQ]".
      iDestruct (_at_primR_load with "P") as (v') "[_ P]".
      iApply (mwp_store _ _ _ _ _ _ v' resv with "Ts P"); [done|constructor|].
      iIntros "!> P". iApply ("HK" with "[] [HQ P]").
      + rewrite (reference_to_ty_eq _ _ _ Hty). iExact "T1".
      + iApply "HQ". by iApply (_at_primR_store with "Ts P"). }
    move: Hoo'. rewrite Hoo => -[?]; subst oo'.
    rewrite Hc.
    iApply (eval2_sound with "M H"); [exact: mrun_glval|exact: mrun_operand| |].
    { by rewrite /= Hok Hp. }
    iIntros (la rv r1 r2 free) "[#T1 %H1] [#T2 %H2] H".
    destruct H1 as (f1 & ->). destruct H2 as (w2 & f2 & -> & Hw2).
    iDestruct "H" as (lv clv resv storedv) "H".
    iAssert [| convert tu (unrealign_head (type_of l)) tl lv clv /\ tr = type_of r /\
               convert tu resT (unrealign_head ty) resv storedv |]%I as %(Hc1 & -> & Hc2).
    { iDestruct "H" as "[(%Hc1 & %Htr & _ & %Hc2 & _) _]". done. }
    have [Hst Hraw] := convert_arith_typed _ _ _ _ _ Hmod Hto Hc2.
    iAssert (has_type storedv (erase_qualifiers ty)) as "#Ts".
    { iApply (has_type_ty_eq _ (unrealign_head ty)).
      { apply bool_decide_pack. by rewrite erase_qualifiers_idemp He2. }
      iApply has_type_prop_has_type_noptr; first exact: arith_type_nonptr.
      by iPureIntro. }
    iApply (mwp_load _ _ _ _ lv); first done.
    iSplit.
    { iDestruct "H" as "[_ H]". iDestruct ("H" $! storedv with "[//]") as "[P _]".
      iDestruct (_at_primR_load with "P") as (v') "[% P]".
      iExists _, v'. by iFrame. }
    iAssert (has_type lv (erase_qualifiers ty)) as "#Tl".
    { iDestruct "H" as "[_ H]". iDestruct ("H" $! storedv with "[//]") as "[P _]".
      rewrite _at_primR. by iDestruct "P" as "(_ & $ & _)". }
    iDestruct (has_type_has_type_prop with "Tl") as %Hlp.
    iIntros "!>" (w1 Hw1).
    rewrite (init_checked_defined _ lv w1) //.
    iApply (mwp_mem _ _ (Fret (Rval storedv 1), KFany_nan (unrealign_head ty) ::
                         KFstore (erase_qualifiers ty) la (Rloc la free) :: K)); first done.
    iSplit.
    - iIntros (m) "Hm". iDestruct "H" as "[(_ & _ & E & _) _]".
      iAssert [| m_binop σ m tu' o tl (type_of r) resT clv w2 resv |]%I as %Hb.
      { iExists clv, rv. iSplit; first by iPureIntro; constructor. iSplit; first done.
        iDestruct "E" as "[%Hpb | E]".
        - iLeft. iPureIntro. exact: eval_binop_pure_mono Hpb.
        - iRight. iApply (mem_interp_binop with "Hm E"). done. }
      have Ha : m_arith σ m tu' o (unrealign_head (type_of l)) tl (type_of r) resT
                  (unrealign_head ty) w1 w2 storedv.
      { exists clv, resv. split_and!; [|exact Hb|].
        - apply: (convert_m_convert tu); [done|done| |exact Hc1].
          apply val_related_erase. by rewrite He1.
        - apply: (convert_m_convert tu); [done|done|constructor|exact Hc2]. }
      iPureIntro. split; first by eauto.
      move=> c' [w' [Hw' ->]]. have -> : w' = storedv by exact: m_arith_det Hw' Ha. done.
    - iNext. iDestruct "H" as "[_ H]".
      iApply any_nan_sound; first done. iIntros "!>" (storedv' Hn Hst').
      have Hraw' : ~~ is_raw storedv' by move: Hn => [->|[? [? [? [_ [-> _]]]]]].
      iDestruct ("H" with "[//]") as "[P HQ]".
      iDestruct (_at_primR_load with "P") as (v') "[_ P]".
      iAssert (has_type storedv' (erase_qualifiers ty)) as "#Ts'".
      { iApply (has_type_ty_eq _ (unrealign_head ty)).
        { apply bool_decide_pack. by rewrite erase_qualifiers_idemp He2. }
        iApply has_type_prop_has_type_noptr; first exact: arith_type_nonptr. done. }
      iApply (mwp_store _ _ _ _ _ _ v' storedv' with "Ts' P"); [done|constructor|].
      iIntros "!> P". iApply ("HK" with "[] [HQ P]").
      + rewrite (reference_to_ty_eq _ _ _ Hty). iExact "T1".
      + iApply "HQ". by iApply (_at_primR_store with "Ts' P").
  Qed.

  (** ** Increment and decrement *)

  (** The computation of [inc_dec_op] on an arithmetic type. *)
  Definition incdec_arith (tu : translation_unit) (o : BinOp) (ty ity : type)
      (v v' : val) : mpred :=
    ∃ v1 v2, [| conv_int tu ty ity v v1 |] ∗ eval_binop tu o ity ity ity v1 (Vint 1) v2 ∗
             [| conv_int tu ity ty v2 v' |].

  Lemma inc_dec_op_arith tu o ty ity v v' :
    is_arithmetic ty -> promote_integral tu ty = Some ity ->
    inc_dec_op tu o ty v v' ⊢ incdec_arith tu o ty ity v v'.
  Proof. move=> /Is_true_true Ha Hp. by rewrite /inc_dec_op Ha Hp. Qed.

  (** The machine after the evaluation of the operand of an increment or a
      decrement. *)
  Lemma incdec_ret_sound tu tu' o ty ity (pre : bool) (p : ptr) (free : FreeTemps.t) v v'
      (R : mpred) K Φ :
    sub_module tu tu' -> tu ⊧ σ ->
    scalar_type ty = Some (ty, false) -> arith_type ty -> arith_type ity ->
    promote_integral tu ty = Some ity ->
    (inc_dec_op tu o ty v v' ∗ True) ∧
      (p |-> primR ty (cQp.mut 1) v ∗ (p |-> primR ty (cQp.mut 1) v' -∗ R)) -∗
    (∀ w, [| val_related ty v w |] -∗ has_type v ty -∗ R -∗
       WPm (Fret (if pre then Rloc p free else Rval w free), K) Φ) -∗
    WPm (Fret (Rloc p free), KFincdec tu' o ty ty ity pre :: K) Φ.
  Proof.
    iIntros (Hsub Hmod Hs Hty Hity Hp) "H HK".
    rewrite (inc_dec_op_arith _ _ _ ity); [|exact: arith_type_is_arithmetic|done].
    iAssert (has_type v ty) as "#Tv".
    { iDestruct "H" as "[_ [P _]]". rewrite _at_primR. by iDestruct "P" as "(_ & $ & _)". }
    iAssert [| has_type_prop v' ty /\ ~~ is_raw v' |]%I as %[Hst Hraw].
    { iDestruct "H" as "[[(% & % & _ & _ & %Hc2) _] _]". iPureIntro. split.
      - by eapply conv_int_well_typed.
      - exact: conv_int_not_raw. }
    iAssert (has_type v' ty) as "#Tv'".
    { iApply has_type_prop_has_type_noptr; first exact: arith_type_nonptr.
      by iPureIntro. }
    iApply (mwp_load _ _ _ _ v); first done.
    iSplit.
    { iDestruct "H" as "[_ [P _]]". iDestruct (_at_primR_load with "P") as (v'') "[% P]".
      iExists _, v''. by iFrame. }
    iDestruct (has_type_has_type_prop with "Tv") as %Hvp.
    iIntros "!>" (w Hw).
    rewrite (init_checked_defined _ v w) //.
    iApply (mwp_mem _ _ (Fret (Rval v' 1),
                         KFstore ty p (if pre then Rloc p free else Rval w free) :: K));
      first done.
    iSplit.
    - iIntros (m) "Hm". iDestruct "H" as "[[(%v1 & %v2 & %Hc1 & E & %Hc2) _] _]".
      iAssert [| m_binop σ m tu' o ity ity ity v1 (Vint 1) v2 |]%I as %Hb.
      { iExists v1, (Vint 1). iSplit; first by iPureIntro; constructor.
        iSplit; first by iPureIntro; constructor.
        iDestruct "E" as "[%Hpb | E]".
        - iLeft. iPureIntro. exact: eval_binop_pure_mono Hpb.
        - iRight. iApply (mem_interp_binop with "Hm E"). done. }
      have Ha : m_arith σ m tu' o ty ity ity ity ty w (Vint 1) v'.
      { exists v1, v2. split_and!; [|exact Hb|].
        - exact: conv_int_m_convert Hsub Hity Hw Hc1.
        - apply: conv_int_m_convert Hsub Hty _ Hc2. constructor. }
      iPureIntro. split; first by eauto.
      move=> c' [w' [Hw' ->]]. have -> : w' = v' by exact: m_arith_det Hw' Ha. done.
    - iNext. iDestruct "H" as "[_ [P HQ]]".
      iDestruct (_at_primR_load with "P") as (v'') "[_ P]".
      iApply (mwp_store _ _ _ _ _ _ v'' v' with "Tv' P"); [done|constructor|].
      iIntros "!> P". iApply ("HK" with "[//] Tv"). iApply "HQ".
      by iApply (_at_primR_store with "Tv' P").
  Qed.

  (** The machine after the evaluation of the operand of an increment or a
      decrement of a pointer object. *)
  Lemma incdec_ptr_ret_sound tu tu' o ty (pre : bool) (p : ptr) (free : FreeTemps.t) v v'
      (R : mpred) K Φ :
    sub_module tu tu' -> is_ptr_type ty ->
    (inc_dec_op tu o ty v v' ∗ True) ∧
      (p |-> primR ty (cQp.mut 1) v ∗ (p |-> primR ty (cQp.mut 1) v' -∗ R)) -∗
    (∀ w, [| val_related ty v w |] -∗ has_type v ty -∗ R -∗
       WPm (Fret (if pre then Rloc p free else Rval w free), K) Φ) -∗
    WPm (Fret (Rloc p free), KFincdec_ptr tu' o ty pre :: K) Φ.
  Proof.
    iIntros (Hsub Hptr) "H HK".
    have [Hpt Hat] := is_ptr_type_pointer _ Hptr.
    rewrite /inc_dec_op Hat Hpt.
    iAssert (has_type v ty) as "#Tv".
    { iDestruct "H" as "[_ [P _]]". rewrite _at_primR. by iDestruct "P" as "(_ & $ & _)". }
    iAssert (has_type v' ty) as "#Tv'".
    { iDestruct "H" as "[[E _] _]". by iApply (eval_binop_ptr_has_type with "E"). }
    iDestruct (has_type_has_type_prop with "Tv'") as %Hv'p.
    have Hraw := ptr_type_not_raw _ _ Hptr Hv'p.
    iApply (mwp_load _ _ _ _ v); first done.
    iSplit.
    { iDestruct "H" as "[_ [P _]]". iDestruct (_at_primR_load with "P") as (v'') "[% P]".
      iExists _, v''. by iFrame. }
    iDestruct (has_type_has_type_prop with "Tv") as %Hvp.
    iIntros "!>" (w Hw).
    rewrite (init_checked_defined _ v w) //.
    iApply (binop1_sound tu tu' _ _ _ _ v (Vint 1) v'); [done|done|constructor|].
    iSplit; first by iDestruct "H" as "[[$ _] _]".
    iNext. iDestruct "H" as "[_ [P HQ]]".
    iDestruct (_at_primR_load with "P") as (v'') "[_ P]".
    iApply (mwp_store _ _ _ _ _ _ v'' v' with "Tv' P"); [done|constructor|].
    iIntros "!> P". iApply ("HK" with "[//] Tv"). iApply "HQ".
    by iApply (_at_primR_store with "Tv' P").
  Qed.

  Lemma pre_op_sound tu ρ o e e0 ty Q :
    (forall tu' K, plan σ (Feval VCl tu' ρ e0, K) =
       if static_ok VCl e0 then plan_incdec tu' ρ o e true K else Aloop) ->
    (static_ok VCl e0 -> ty_eq (type_of e0) (type_of e)) ->
    pre_op tu ρ o ty e Q ⊢ wp_lval tu ρ e0 Q.
  Proof.
    move=> Hplan Hok0. rewrite /pre_op wp_lval_unseal /wp_lval_m.
    iIntros "H" (tu' Hsub) "#M". iIntros (K Φ) "HK".
    destruct (static_ok VCl e0) eqn:Hok;
      last by iApply mwp_loop; rewrite Hplan ?Hok.
    have Hty : ty_eq (type_of e0) (type_of e) by apply Hok0; rewrite ?Hok.
    iDestruct (denoteModule_weaken with "M") as "#Mtu"; first done.
    iDestruct (observe [| tu ⊧ σ |] with "Mtu") as %Hmod.
    destruct (plan_incdec_cases tu tu' ρ o e true K Hsub) as
      [Hp | [(ity & Hs & Hu & Hpr & Ha & Hi & Hp) | (Hs & Hu & Hptr & Hp)]].
    { iApply mwp_loop. by rewrite Hplan ?Hok Hp. }
    all: iApply mwp_tau; first by rewrite Hplan ?Hok Hp.
    all: iNext; iApply ("H" $! tu' with "[//] M"); iIntros (p free) "#T H";
      iDestruct "H" as (v v') "H"; rewrite Hu.
    1: iApply (incdec_ret_sound with "H"); [done..|].
    2: iApply (incdec_ptr_ret_sound with "H"); [done..|].
    all: iIntros (w Hw) "_ Q"; iApply ("HK" with "[] Q").
    all: by rewrite (reference_to_ty_eq _ _ _ Hty).
  Qed.

  Lemma post_op_sound tu ρ o e e0 ty Q :
    (forall tu' K, plan σ (Feval VCo tu' ρ e0, K) =
       if static_ok VCo e0 then plan_incdec tu' ρ o e false K else Aloop) ->
    (static_ok VCo e0 -> ty_eq (type_of e0) (type_of e)) ->
    post_op tu ρ o ty e Q ⊢ wp_operand tu ρ e0 Q.
  Proof.
    move=> Hplan Hok0. rewrite /post_op wp_lval_unseal wp_operand_unseal /wp_lval_m.
    iIntros "H" (tu' Hsub) "#M". iIntros (K Φ) "HK".
    destruct (static_ok VCo e0) eqn:Hok;
      last by iApply mwp_loop; rewrite Hplan ?Hok.
    have Hty : ty_eq (type_of e0) (type_of e) by apply Hok0; rewrite ?Hok.
    have Hty' : ty_eq (type_of e0) (erase_qualifiers (type_of e))
      by exact: ty_eq_trans Hty (ty_eq_erase_r _).
    iDestruct (denoteModule_weaken with "M") as "#Mtu"; first done.
    iDestruct (observe [| tu ⊧ σ |] with "Mtu") as %Hmod.
    destruct (plan_incdec_cases tu tu' ρ o e false K Hsub) as
      [Hp | [(ity & Hs & Hu & Hpr & Ha & Hi & Hp) | (Hs & Hu & Hptr & Hp)]].
    { iApply mwp_loop. by rewrite Hplan ?Hok Hp. }
    all: iApply mwp_tau; first by rewrite Hplan ?Hok Hp.
    all: iNext; iApply ("H" $! tu' with "[//] M"); iIntros (p free) "_ H";
      iDestruct "H" as (v v') "H"; rewrite Hu.
    1: iApply (incdec_ret_sound with "H"); [done..|].
    2: iApply (incdec_ptr_ret_sound with "H"); [done..|].
    all: iIntros (w Hw) "Tv Q"; iApply ("HK" with "[Tv] Q").
    1,3: by rewrite (has_type_ty_eq _ _ _ Hty').
    all: iPureIntro; apply: val_related_ty_eq Hw; exact: ty_eq_sym.
  Qed.

  Lemma wp_lval_preinc : RULE (@E_rules.wp_lval_preinc).
  Proof.
    intros tu ρ e ty Q. apply pre_op_sound; first done. by move=> H; exact H.
  Qed.

  Lemma wp_lval_predec : RULE (@E_rules.wp_lval_predec).
  Proof.
    intros tu ρ e ty Q. apply pre_op_sound; first done. by move=> H; exact H.
  Qed.

  Lemma wp_operand_postinc : RULE (@E_rules.wp_operand_postinc).
  Proof.
    intros tu ρ e ty Q. apply post_op_sound; first done. by move=> H; exact H.
  Qed.

  Lemma wp_operand_postdec : RULE (@E_rules.wp_operand_postdec).
  Proof.
    intros tu ρ e ty Q. apply post_op_sound; first done. by move=> H; exact H.
  Qed.
End with_cpp.

End expr_binop_sound_F.
