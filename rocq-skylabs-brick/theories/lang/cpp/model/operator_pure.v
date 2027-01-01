(*
 * Copyright (c) 2026 BlueRock Security, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)

(** * A model of the pure operators

    This file gives [OPERATOR_PURE_MODEL], an instance of
    [OPERATOR_INTF_FUNCTOR] (semantics/operator.v). The module defines
    [eval_unop] and [eval_binop_pure] as inductive relations with one
    constructor for each introduction axiom of the interface. The constructors
    carry the side conditions of the axioms. [eval_binop_pure] applies the
    relation to the erased types, thus [eval_binop_pure_erase_all] holds.

    After the module, section [model_properties] proves three properties of
    the model that the development in [model/opsem] assumes:
    - determinism ([eval_unop_det], [eval_binop_pure_det]): the operator part
      of [MachineDet];
    - monotonicity in the translation unit ([eval_unop_mono],
      [eval_binop_pure_mono]): [OperatorMono];
    - no pointer result ([eval_binop_pure_nonptr]): [OperatorPtr].

    What this file does not show: BRiCk still uses the axiomatized instance
    [OPERATOR_INTF_AXIOM]. This module is a second instance of the interface.
    Thus the lemmas show that the assumptions of [model/opsem] are consistent
    with the interface. They do not show that the assumptions hold for
    [OPERATOR_INTF_AXIOM]. *)

Require Import skylabs.prelude.base.
Require Import skylabs.prelude.numbers.
Require Import skylabs.lang.cpp.syntax.
Require Import skylabs.lang.cpp.semantics.values.
Require Import skylabs.lang.cpp.semantics.operator.

#[local] Open Scope Z_scope.

(** ** Arithmetic facts *)
Section bounds.
  #[local] Lemma pow2_pos k : 0 <= k -> 0 < 2 ^ k.
  Proof. intros. apply Z.pow_pos_nonneg; lia. Qed.

  #[local] Lemma shiftr_zero_iff k v :
    0 <= k -> Z.shiftr v k = 0 <-> 0 <= v < 2 ^ k.
  Proof.
    intros Hk. have Hp := pow2_pos k Hk.
    rewrite Z.shiftr_div_pow2 //. split.
    - intros H.
      have H1 := Z.mul_div_le v (2 ^ k) Hp.
      have H2 := Z.mul_succ_div_gt v (2 ^ k) Hp.
      rewrite H in H1 H2. lia.
    - intros Hv. symmetry.
      apply (Z.div_unique v (2 ^ k) 0 v); [left|]; lia.
  Qed.

  #[local] Lemma shiftr_m1_iff k v :
    0 <= k -> Z.shiftr v k = -1 <-> - 2 ^ k <= v < 0.
  Proof.
    intros Hk. have Hp := pow2_pos k Hk.
    rewrite Z.shiftr_div_pow2 //. split.
    - intros H.
      have H1 := Z.mul_div_le v (2 ^ k) Hp.
      have H2 := Z.mul_succ_div_gt v (2 ^ k) Hp.
      rewrite H in H1 H2. lia.
    - intros Hv. symmetry.
      apply (Z.div_unique v (2 ^ k) (-1) (v + 2 ^ k)); [left|]; lia.
  Qed.

  #[local] Lemma bound_iff w sgn v :
    bitsize.bound w sgn v <->
    match sgn with
    | Signed =>
        Z.shiftr v (Z.of_N (bitsize.bitsN w) - 1) = 0 \/
        Z.shiftr v (Z.of_N (bitsize.bitsN w) - 1) = -1
    | Unsigned => Z.shiftr v (Z.of_N (bitsize.bitsN w)) = 0
    end.
  Proof.
    have Hn : 1 <= Z.of_N (bitsize.bitsN w).
    { destruct w; cbv; intros Hc; discriminate Hc. }
    destruct sgn;
      unfold bitsize.bound, bitsize.min_val, bitsize.max_val,
        bits_min_val, bits_max_val;
      cbv beta iota.
    - rewrite shiftr_zero_iff; [|lia]. rewrite shiftr_m1_iff; [|lia].
      split; intros; lia.
    - rewrite shiftr_zero_iff; [|lia]. split; intros; lia.
  Qed.

  (** The bitwise operators respect the bounds of every integer type. *)
  Lemma bound_bitwise (op : Z -> Z -> Z)
      (Hsh : forall x y n, Z.shiftr (op x y) n = op (Z.shiftr x n) (Z.shiftr y n))
      (Hcl : forall x y, (x = 0 \/ x = -1) -> (y = 0 \/ y = -1) ->
             op x y = 0 \/ op x y = -1)
      (H0 : op 0 0 = 0) w sgn a b :
    bitsize.bound w sgn a -> bitsize.bound w sgn b -> bitsize.bound w sgn (op a b).
  Proof.
    rewrite !bound_iff. destruct sgn; cbv beta iota; rewrite Hsh.
    - by apply Hcl.
    - intros -> ->. exact H0.
  Qed.

  (** The remainder is between zero and the dividend. *)
  Lemma bound_rem w sgn a b :
    b <> 0 -> bitsize.bound w sgn a -> bitsize.bound w sgn (Z.rem a b).
  Proof.
    intros Hb.
    have Hmin : bitsize.min_val w sgn <= 0.
    { destruct w, sgn; vm_compute; intros Hc; discriminate Hc. }
    have Hmax : 0 <= bitsize.max_val w sgn.
    { destruct w, sgn; vm_compute; intros Hc; discriminate Hc. }
    have Habs : Z.abs (Z.rem a b) <= Z.abs a.
    { rewrite -Z.rem_abs //. apply Z.rem_le; lia. }
    rewrite /bitsize.bound. intros Ha.
    destruct (Z.le_gt_cases 0 a) as [Hpos|Hneg].
    - have := Z.rem_nonneg a b Hb Hpos. lia.
    - have := Z.rem_nonpos a b Hb ltac:(lia). lia.
  Qed.
End bounds.

(** ** Facts about types and erasure *)
Section types.
  Lemma arith_as_erase ty : arith_as (erase_qualifiers ty) = arith_as ty.
  Proof.
    rewrite /arith_as drop_erase_qualifiers -(erase_drop_qualifiers ty).
    destruct (drop_qualifiers ty) eqn:E; cbn; try reflexivity.
    exfalso. exact: unqual_drop_qualifiers E.
  Qed.

  Lemma supports_arith_erase ty :
    supports_arith ty -> supports_arith (erase_qualifiers ty).
  Proof. intros [H]. constructor. by rewrite arith_as_erase. Qed.

  Lemma supports_arith_inv ty :
    supports_arith ty -> exists sz sgn, drop_qualifiers ty = Tnum sz sgn.
  Proof.
    intros [H]. move: H. rewrite /arith_as.
    destruct (drop_qualifiers ty); intros H; try congruence. eauto.
  Qed.

  Context {σ : genv}.

  Lemma ht_erase v ty :
    has_type_prop v ty -> has_type_prop v (erase_qualifiers ty).
  Proof. apply has_type_prop_erase_qualifiers. Qed.

  Lemma ht_unerase v ty :
    has_type_prop v (erase_qualifiers ty) -> has_type_prop v ty.
  Proof. apply has_type_prop_erase_qualifiers. Qed.

  Lemma has_type_prop_Vint_arith ty sz sgn :
    drop_qualifiers ty = Tnum sz sgn ->
    forall z, has_type_prop (Vint z) ty <-> bitsize.bound (int_rank.bitsize (genv_abi σ) sz) sgn z.
  Proof. intros Hd z. by rewrite has_type_prop_drop_qualifiers Hd -(has_int_type _ (HA:=GenvAbiFor_refl _ _)). Qed.

  Lemma has_type_rem ty a b :
    supports_arith ty -> b <> 0 ->
    has_type_prop (Vint a) ty -> has_type_prop (Vint (Z.rem a b)) ty.
  Proof.
    intros (sz & sgn & Hd)%supports_arith_inv Hb Ha.
    apply (has_type_prop_Vint_arith _ _ _ Hd) in Ha.
    apply (has_type_prop_Vint_arith _ _ _ Hd).
    by apply bound_rem.
  Qed.

  Lemma has_type_bitwise (op : Z -> Z -> Z) ty a b :
    (forall x y n, Z.shiftr (op x y) n = op (Z.shiftr x n) (Z.shiftr y n)) ->
    (forall x y, (x = 0 \/ x = -1) -> (y = 0 \/ y = -1) ->
     op x y = 0 \/ op x y = -1) ->
    op 0 0 = 0 ->
    supports_arith ty ->
    has_type_prop (Vint a) ty -> has_type_prop (Vint b) ty ->
    has_type_prop (Vint (op a b)) ty.
  Proof.
    intros Hsh Hcl H0 (sz & sgn & Hd)%supports_arith_inv Ha Hb.
    apply (has_type_prop_Vint_arith _ _ _ Hd) in Ha, Hb.
    apply (has_type_prop_Vint_arith _ _ _ Hd).
    by apply bound_bitwise.
  Qed.
End types.

(** ** The model *)
Module OPERATOR_PURE_MODEL <: OPERATOR_INTF_FUNCTOR PTRS_INTF_AXIOM VALUES_INTF_AXIOM.

  (** *** Operator tables *)
  Definition int_arith_op (bo : BinOp) : option (Z -> Z -> Z) :=
    match bo with
    | Badd => Some Z.add
    | Bsub => Some Z.sub
    | Bmul => Some Z.mul
    | _ => None
    end.

  Definition int_bitwise_op (bo : BinOp) : option (Z -> Z -> Z) :=
    match bo with
    | Bor => Some Z.lor
    | Band => Some Z.land
    | Bxor => Some Z.lxor
    | _ => None
    end.

  Definition int_rel_op (bo : BinOp) : option (Z -> Z -> Prop) :=
    match bo with
    | Beq => Some (@eq Z)
    | Bneq => Some (fun a b => a <> b)
    | Blt => Some Z.lt
    | Bgt => Some Z.gt
    | Ble => Some Z.le
    | Bge => Some Z.ge
    | _ => None
    end.

  Definition float_arith_op (bo : BinOp) :
      option (forall f, float_type.car f -> float_type.car f -> float_type.car f) :=
    match bo with
    | Badd => Some (@float_value.add)
    | Bsub => Some (@float_value.sub)
    | Bmul => Some (@float_value.mul)
    | Bdiv => Some (@float_value.div)
    | _ => None
    end.

  Definition float_rel_op (bo : BinOp) :
      option (forall f, float_type.car f -> float_type.car f -> bool) :=
    match bo with
    | Beq => Some (@float_value.eqb)
    | Bneq => Some (@float_value.neqb)
    | Blt => Some (@float_value.ltb)
    | Bgt => Some (@float_value.gtb)
    | Ble => Some (@float_value.leb)
    | Bge => Some (@float_value.geb)
    | _ => None
    end.

  (** The same as [supports_rel] and [relop_result_type] below. *)
  Definition rel_ok (ty : type) : Prop :=
    supports_arith ty \/
    match drop_qualifiers ty with
    | Tfloat_ _ => True
    | Tenum _ => True
    | _ => False
    end.

  Definition relop_ok (ty : type) : Prop :=
    match ty with
    | Tint
    | Tbool => True
    | _ => False
    end.

  Lemma rel_ok_erase ty : rel_ok ty -> rel_ok (erase_qualifiers ty).
  Proof.
    intros [Hs|Hm]; [left; by apply supports_arith_erase|right].
    move: Hm. rewrite drop_erase_qualifiers -(erase_drop_qualifiers ty).
    destruct (drop_qualifiers ty); cbn; tauto.
  Qed.

  Lemma relop_ok_erase ty : relop_ok ty -> erase_qualifiers ty = ty.
  Proof.
    rewrite /relop_ok. intros H. destruct ty; simpl in H; try reflexivity; contradiction.
  Qed.

  Lemma relop_ok_has_type {σ : genv} ty b :
    relop_ok ty -> has_type_prop (Vbool b) ty.
  Proof.
    rewrite /relop_ok. intros H.
    destruct ty; simpl in H; try contradiction; repeat case_match; try contradiction;
      first
        [ apply has_type_prop_bool; by eexists
        | apply/(has_int_type _ (HA:=GenvAbiFor_refl _ _)); destruct b; split; vm_compute; intros Hc; discriminate Hc ].
  Qed.

  (** *** Unary operators *)
  Inductive unop_ok {σ : genv} : UnOp -> type -> type -> val -> val -> Prop :=
  | uo_not_bool (a : bool) :
      unop_ok Unot Tbool Tbool (Vbool a) (Vbool (negb a))
  | uo_not_float ft (a : float_type.car ft) :
      unop_ok Unot (Tfloat_ ft) Tbool
        (Vfloat ft a) (Vbool (negb (float_value.is_true a)))
  | uo_bnot w (sgn : signed) (a b : Z) :
      b = match sgn with
          | Signed => -1 - a
          | Unsigned => bitFlipZU (int_rank.bitsN (genv_abi σ) w) a
          end ->
      has_type_prop (Vint a) (Tnum w sgn) ->
      has_type_prop (Vint b) (Tnum w sgn) ->
      unop_ok Ubnot (Tnum w sgn) (Tnum w sgn) (Vint a) (Vint b)
  | uo_plus_int ty (a : Z) :
      supports_arith ty ->
      has_type_prop (Vint a) ty ->
      unop_ok Uplus ty ty (Vint a) (Vint a)
  | uo_plus_float f (a : float_type.car f) :
      unop_ok Uplus (Tfloat_ f) (Tfloat_ f) (Vfloat f a) (Vfloat f a)
  | uo_minus_int ty (a c : Z) :
      has_type_prop (Vint a) ty ->
      match arith_as ty with
      | Some (_, Signed) => c = 0 - a
      | Some (w, Unsigned) => c = trim (int_rank.bitsN (genv_abi σ) w) (0 - a)
      | None => False
      end ->
      has_type_prop (Vint c) ty ->
      unop_ok Uminus ty ty (Vint a) (Vint c)
  | uo_plus_float_open f :
      unop_ok Uplus (Tfloat_ f) (Tfloat_ f) (Vfloat_open f) (Vfloat_open f)
  | uo_minus_float f (a : float_type.car f) :
      abi.fp_compares (genv_abi σ) = true ->
      unop_ok Uminus (Tfloat_ f) (Tfloat_ f)
        (Vfloat f a) (Vfloat f (float_value.opp a))
  | uo_minus_float_open f :
      unop_ok Uminus (Tfloat_ f) (Tfloat_ f) (Vfloat_open f) (Vfloat_open f).

  (** The relation does not depend on the translation unit. *)
  Definition eval_unop {σ : genv} (_ : translation_unit) (o : UnOp)
      (argT resT : type) (arg res : val) : Prop :=
    unop_ok o argT resT arg res.

  Lemma unop_ok_wt {σ : genv} o t1 t2 v1 v2 :
    unop_ok o t1 t2 v1 v2 -> has_type_prop v1 t1 /\ has_type_prop v2 t2.
  Proof.
    destruct 1; split; try assumption;
      first [ apply has_float_type
            | apply has_float_open_type
            | apply has_type_prop_bool; by eexists ].
  Qed.

  Lemma eval_unop_pure_well_typed : forall `{MOD : tu ⊧ σ} uo ty1 ty2 v1 v2,
      eval_unop tu uo ty1 ty2 v1 v2 ->
      has_type_prop v1 ty1 /\ has_type_prop v2 ty2.
  Proof. intros tu σ MOD uo ty1 ty2 v1 v2 H. exact: unop_ok_wt H. Qed.

  (** *** Binary operators *)
  Inductive binop_ok {σ : genv} (lv : lang_version.t) :
      BinOp -> type -> type -> type -> val -> val -> val -> Prop :=
  | bo_arith bo (o : Z -> Z -> Z) ty (a b c : Z) :
      int_arith_op bo = Some o ->
      has_type_prop (Vint a) ty ->
      has_type_prop (Vint b) ty ->
      match arith_as ty with
      | Some (_, Signed) => c = o a b
      | Some (sz, Unsigned) => c = trim (int_rank.bitsN (genv_abi σ) sz) (o a b)
      | None => False
      end ->
      has_type_prop (Vint c) ty ->
      binop_ok lv bo ty ty ty (Vint a) (Vint b) (Vint c)
  | bo_farith bo
      (o : forall f, float_type.car f -> float_type.car f -> float_type.car f)
      f (a b : float_type.car f) :
      float_arith_op bo = Some o ->
      abi.fp_arith (genv_abi σ) bo f = abi.Fp_rounded ->
      binop_ok lv bo (Tfloat_ f) (Tfloat_ f) (Tfloat_ f)
        (Vfloat f a) (Vfloat f b) (Vfloat f (o f a b))
  | bo_farith_open bo f (v1 v2 : val) :
      match bo with Badd | Bsub | Bmul | Bdiv => True | _ => False end ->
      has_type_prop v1 (Tfloat_ f) ->
      has_type_prop v2 (Tfloat_ f) ->
      match abi.fp_arith (genv_abi σ) bo f with
      | abi.Fp_open => True
      | abi.Fp_rounded => v1 = Vfloat_open f \/ v2 = Vfloat_open f
      | abi.Fp_no_rule => False
      end ->
      binop_ok lv bo (Tfloat_ f) (Tfloat_ f) (Tfloat_ f) v1 v2 (Vfloat_open f)
  | bo_div ty (a b : Z) :
      supports_arith ty ->
      b <> 0 ->
      has_type_prop (Vint a) ty ->
      has_type_prop (Vint b) ty ->
      has_type_prop (Vint (Z.quot a b)) ty ->
      binop_ok lv Bdiv ty ty ty (Vint a) (Vint b) (Vint (Z.quot a b))
  | bo_mod ty (a b : Z) :
      supports_arith ty ->
      b <> 0 ->
      has_type_prop (Vint a) ty ->
      has_type_prop (Vint b) ty ->
      has_type_prop (Vint (Z.quot a b)) ty ->
      has_type_prop (Vint (Z.rem a b)) ty ->
      binop_ok lv Bmod ty ty ty (Vint a) (Vint b) (Vint (Z.rem a b))
  | bo_bitwise bo (o : Z -> Z -> Z) ty (a b : Z) :
      int_bitwise_op bo = Some o ->
      supports_arith ty ->
      has_type_prop (Vint a) ty ->
      has_type_prop (Vint b) ty ->
      has_type_prop (Vint (o a b)) ty ->
      binop_ok lv bo ty ty ty (Vint a) (Vint b) (Vint (o a b))
  | bo_shl ty ty_by w sgn (a b c : Z) :
      supports_arith ty_by ->
      arith_as ty = Some (w, sgn) ->
      (0 <= b < int_rank.bitsN (genv_abi σ) w)%Z ->
      (if lang_version.le lang_version.Cpp20 lv then True
       else match sgn with
            | Signed => (0 <= a)%Z /\
                has_type_prop (Vint (Z.shiftl a b)) (Tnum w Unsigned)
            | Unsigned => True
            end) ->
      has_type_prop (Vint a) ty ->
      has_type_prop (Vint b) ty_by ->
      c = match sgn with
          | Signed => to_signed (int_rank.bitsize (genv_abi σ) w) (Z.shiftl a b)
          | Unsigned => trim (int_rank.bitsN (genv_abi σ) w) (Z.shiftl a b)
          end ->
      has_type_prop (Vint c) ty ->
      binop_ok lv Bshl ty ty_by ty (Vint a) (Vint b) (Vint c)
  | bo_shr ty ty_by w sgn (a b c : Z) :
      supports_arith ty_by ->
      arith_as ty = Some (w, sgn) ->
      (0 <= b < int_rank.bitsN (genv_abi σ) w)%Z ->
      (if lang_version.le lang_version.Cpp20 lv then True
       else (0 <= a)%Z) ->
      has_type_prop (Vint a) ty ->
      has_type_prop (Vint b) ty_by ->
      c = match sgn with
          | Signed => Z.shiftr a b
          | Unsigned => trim (int_rank.bitsN (genv_abi σ) w) (Z.shiftr a b)
          end ->
      has_type_prop (Vint c) ty ->
      binop_ok lv Bshr ty ty_by ty (Vint a) (Vint b) (Vint c)
  | bo_rel bo (o : Z -> Z -> Prop) {RD : RelDecision o} ty ty' (av bv : Z) :
      int_rel_op bo = Some o ->
      rel_ok ty ->
      relop_ok ty' ->
      has_type_prop (Vint av) ty ->
      has_type_prop (Vint bv) ty ->
      binop_ok lv bo ty ty ty' (Vint av) (Vint bv) (Vbool (bool_decide (o av bv)))
  | bo_frel bo (o : forall f, float_type.car f -> float_type.car f -> bool)
      f ty' (av bv : float_type.car f) :
      float_rel_op bo = Some o ->
      abi.fp_compares (genv_abi σ) = true ->
      relop_ok ty' ->
      binop_ok lv bo (Tfloat_ f) (Tfloat_ f) ty'
        (Vfloat f av) (Vfloat f bv) (Vbool (o f av bv))
  | bo_eq_nullptr ty' :
      relop_ok ty' ->
      binop_ok lv Beq Tnullptr Tnullptr ty'
        (Vptr PTRS_INTF_AXIOM.nullptr) (Vptr PTRS_INTF_AXIOM.nullptr) (Vbool true)
  | bo_neq_nullptr ty' :
      relop_ok ty' ->
      binop_ok lv Bneq Tnullptr Tnullptr ty'
        (Vptr PTRS_INTF_AXIOM.nullptr) (Vptr PTRS_INTF_AXIOM.nullptr) (Vbool false).

  (** The relation applies to the erased types. It depends on the
      translation unit only through the language version. *)
  Definition eval_binop_pure `{σ : genv} (tu : translation_unit) (bo : BinOp)
      (lhsT rhsT resT : type) (lhs rhs res : val) : Prop :=
    binop_ok (language_version tu) bo (erase_qualifiers lhsT)
      (erase_qualifiers rhsT) (erase_qualifiers resT) lhs rhs res.

  Lemma bp_intro {σ : genv} tu bo t1 t2 t3 v1 v2 v3 :
    binop_ok (language_version tu) bo (erase_qualifiers t1)
      (erase_qualifiers t2) (erase_qualifiers t3) v1 v2 v3 ->
    eval_binop_pure tu bo t1 t2 t3 v1 v2 v3.
  Proof. done. Qed.

  Lemma binop_ok_wt {σ : genv} lv bo t1 t2 t3 v1 v2 v3 :
    binop_ok lv bo t1 t2 t3 v1 v2 v3 ->
    has_type_prop v1 t1 /\ has_type_prop v2 t2 /\ has_type_prop v3 t3.
  Proof.
    destruct 1; split_and!; try assumption;
      first [ apply has_float_type
            | apply has_float_open_type
            | by apply relop_ok_has_type
            | by apply has_type_prop_nullptr ].
  Qed.

  Lemma eval_binop_pure_well_typed : forall `{MOD : tu ⊧ σ} bo ty1 ty2 ty3 v1 v2 v3,
      eval_binop_pure tu bo ty1 ty2 ty3 v1 v2 v3 ->
      has_type_prop v1 ty1 /\ has_type_prop v2 ty2 /\ has_type_prop v3 ty3.
  Proof.
    intros tu σ MOD bo ty1 ty2 ty3 v1 v2 v3 H.
    apply binop_ok_wt in H as (H1 & H2 & H3).
    split_and!; by apply ht_unerase.
  Qed.

  Lemma eval_binop_pure_erase_all :
    forall
      `{σ : genv} (tu : translation_unit) (b : BinOp)
      (lhsT rhsT resT : type) (lhs rhs res : val),
      eval_binop_pure tu b (erase_qualifiers lhsT) (erase_qualifiers rhsT) (erase_qualifiers resT) lhs rhs res <->
      eval_binop_pure tu b lhsT rhsT resT lhs rhs res.
  Proof. intros. by rewrite /eval_binop_pure !erase_qualifiers_idemp. Qed.

  (** *** Determinism, monotonicity, no pointer result *)
  #[local] Ltac det_tac :=
    repeat match goal with
           | H1 : ?e = Some _, H2 : ?e = Some _ |- _ =>
               rewrite H1 in H2; simplify_eq/=
           end;
    repeat (case_match; simplify_eq/=); try done; try contradiction;
    try (f_equal; apply bool_decide_ext; done);
    try naive_solver;
    try (repeat match goal with x : bool |- _ => destruct x end;
         simplify_eq/=; done).

  Lemma unop_ok_det {σ : genv} o t1 t v r1 r2 :
    unop_ok o t1 t v r1 -> unop_ok o t1 t v r2 -> r1 = r2.
  Proof.
    intros Hfst. destruct Hfst; intros Hsnd; inversion Hsnd; simplify_eq/=; det_tac.
  Qed.

  (** No operand of a pure operator has a pointer type. The pointer
      operators (arithmetic, difference, comparison) are in
      [eval_binop_impure]. *)
  Lemma binop_ok_nonptr_args {σ : genv} lv bo t1 t2 t3 v1 v2 v3 t' :
    binop_ok lv bo t1 t2 t3 v1 v2 v3 -> t1 <> Tptr t' /\ t2 <> Tptr t'.
  Proof.
    destruct 1; split; intros Ht; try discriminate Ht; subst;
      try (match goal with H : supports_arith _ |- _ =>
             destruct H as [H]; by apply H end);
      simpl in *; try discriminate; try contradiction.
    all: match goal with H : rel_ok _ |- _ => destruct H as [[Hr]|Hr] end;
      [by apply Hr|done].
  Qed.

  Lemma binop_ok_det {σ : genv} lv bo t1 t2 t3 v1 v2 r1 r2 :
    binop_ok lv bo t1 t2 t3 v1 v2 r1 -> binop_ok lv bo t1 t2 t3 v1 v2 r2 -> r1 = r2.
  Proof.
    intros Hfst. destruct Hfst;
      repeat match goal with bo : BinOp |- _ => destruct bo end;
      simplify_eq/=; intros Hsnd; inversion Hsnd; simplify_eq/=; det_tac.
  (* An operator on integers has no operand of a floating-point type. *)
  all: match goal with H : supports_arith (Tfloat_ _) |- _ =>
         destruct H as [H]; by destruct H end.
  Qed.

  Lemma binop_ok_nonptr {σ : genv} lv bo t1 t2 t3 v1 v2 v3 t' :
    binop_ok lv bo t1 t2 t3 v1 v2 v3 -> t3 <> Tptr t'.
  Proof.
    destruct 1; intros Ht; try discriminate Ht; subst;
      try (match goal with H : supports_arith _ |- _ =>
             destruct H as [H]; by apply H end);
      simpl in *; try discriminate; try contradiction.
  Qed.

  (** *** The rules of the interface *)

Section operator_axioms.
  Context {σ : genv} (tu : translation_unit).
  #[local] Notation eval_unop := (eval_unop tu).
  #[local] Notation eval_binop_pure := (eval_binop_pure tu).

(** * Unary Operators *)

Lemma eval_not_bool : forall a,
    eval_unop Unot Tbool Tbool (Vbool a) (Vbool (negb a)).
Proof. intros. apply uo_not_bool. Qed.

Lemma eval_not_float : forall ft (a : float_type.car ft),
    eval_unop Unot (Tfloat_ ft) Tbool
      (Vfloat ft a) (Vbool (negb (float_value.is_true a))).
Proof. intros. apply uo_not_float. Qed.

Lemma eval_unop_not : forall w (sgn : signed) (a : Z),
    let b := match sgn with
             | Signed => -1 - a
             | Unsigned => bitFlipZU (int_rank.bitsN (genv_abi σ) w) a
             end in
    has_type_prop (Vint a) (Tnum w sgn) ->
    has_type_prop (Vint b) (Tnum w sgn) ->
    eval_unop Ubnot (Tnum w sgn) (Tnum w sgn)
              (Vint a) (Vint b).
Proof. cbv zeta. intros. by eapply uo_bnot. Qed.
Lemma eval_unop_not_abi w {info} {HA : GenvAbiFor σ w info} (sgn : signed) (a : Z) :
    let b := match sgn with
             | Signed => -1 - a
             | Unsigned => bitFlipZU (int_rank.bitsN info w) a
             end in
    has_type_prop (Vint a) (Tnum w sgn) ->
    has_type_prop (Vint b) (Tnum w sgn) ->
    eval_unop Ubnot (Tnum w sgn) (Tnum w sgn)
              (Vint a) (Vint b).
Proof. destruct HA as [[<-]]. exact: eval_unop_not. Qed.

Lemma eval_plus_int : forall `{supports_arith ty} a,
    has_type_prop (Vint a) ty ->
    eval_unop Uplus ty ty (Vint a) (Vint a).
Proof. intros. by apply uo_plus_int. Qed.
Lemma eval_plus_float : forall f a,
    eval_unop Uplus (Tfloat_ f) (Tfloat_ f) (Vfloat f a) (Vfloat f a).
Proof. intros. apply uo_plus_float. Qed.

Lemma eval_minus_int : forall ty a c,
    has_type_prop (Vint a) ty ->
    match arith_as ty with
    | Some (_, Signed) => c = 0 - a
    | Some (w, Unsigned) => c = trim (int_rank.bitsN (genv_abi σ) w) (0 - a)
    | None => False
    end ->
    has_type_prop (Vint c) ty ->
    eval_unop Uminus ty ty (Vint a) (Vint c).
Proof. intros. by apply uo_minus_int. Qed.
Lemma eval_minus_int_abi {info} {HA : GenvAbi σ info} : forall ty a c,
    has_type_prop (Vint a) ty ->
    match arith_as ty with
    | Some (_, Signed) => c = 0 - a
    | Some (w, Unsigned) => c = trim (int_rank.bitsN info w) (0 - a)
    | None => False
    end ->
    has_type_prop (Vint c) ty ->
    eval_unop Uminus ty ty (Vint a) (Vint c).
Proof. destruct HA as [<-]. exact: eval_minus_int. Qed.
Lemma eval_minus_float : forall f a,
    abi.fp_compares (genv_abi σ) = true ->
    eval_unop Uminus (Tfloat_ f) (Tfloat_ f)
      (Vfloat f a) (Vfloat f (float_value.opp a)).
Proof. intros. by apply uo_minus_float. Qed.
Lemma eval_minus_float_abi {info} {HA : GenvAbi σ info} : forall f a,
    abi.fp_compares info = true ->
    eval_unop Uminus (Tfloat_ f) (Tfloat_ f)
      (Vfloat f a) (Vfloat f (float_value.opp a)).
Proof. destruct HA as [<-]. exact: eval_minus_float. Qed.
Lemma eval_plus_float_open : forall f,
    eval_unop Uplus (Tfloat_ f) (Tfloat_ f) (Vfloat_open f) (Vfloat_open f).
Proof. intros. apply uo_plus_float_open. Qed.
Lemma eval_minus_float_open : forall f,
    eval_unop Uminus (Tfloat_ f) (Tfloat_ f) (Vfloat_open f) (Vfloat_open f).
Proof. intros. apply uo_minus_float_open. Qed.

(** * Binary Operators *)

Let eval_int_op (info : abi.t) (bo : BinOp) (o : Z -> Z -> Z) : Prop :=
  forall ty (a b c : Z),
    has_type_prop (Vint a) ty ->
    has_type_prop (Vint b) ty ->
    match arith_as ty with
    | Some (_, Signed) => c = o a b
    | Some (sz, Unsigned) => c = trim (int_rank.bitsN info sz) (o a b)
    | None => False
    end ->
    has_type_prop (Vint c) ty ->
    eval_binop_pure bo ty ty ty (Vint a) (Vint b) (Vint c).

#[local] Ltac int_op_tac op :=
  intros ty a b c Ha Hb Hm Hc; apply bp_intro;
  eapply bo_arith with (o := op);
  [ done | by apply ht_erase | by apply ht_erase
  | by rewrite arith_as_erase | by apply ht_erase ].

Lemma eval_add : Hnf (eval_int_op (genv_abi σ) Badd Z.add).
Proof. int_op_tac Z.add. Qed.
Lemma eval_sub : Hnf (eval_int_op (genv_abi σ) Bsub Z.sub).
Proof. int_op_tac Z.sub. Qed.
Lemma eval_mul : Hnf (eval_int_op (genv_abi σ) Bmul Z.mul).
Proof. int_op_tac Z.mul. Qed.
Lemma eval_add_abi {info} {HA : GenvAbi σ info} : Hnf (eval_int_op info Badd Z.add).
Proof. destruct HA as [<-]. exact: eval_add. Qed.
Lemma eval_sub_abi {info} {HA : GenvAbi σ info} : Hnf (eval_int_op info Bsub Z.sub).
Proof. destruct HA as [<-]. exact: eval_sub. Qed.
Lemma eval_mul_abi {info} {HA : GenvAbi σ info} : Hnf (eval_int_op info Bmul Z.mul).
Proof. destruct HA as [<-]. exact: eval_mul. Qed.

Let eval_float_op (info : abi.t) (bo : BinOp)
    (o : forall f, float_type.car f -> float_type.car f -> float_type.car f) : Prop :=
  forall f (a b : float_type.car f),
    let c := o f a b in
    abi.fp_arith info bo f = abi.Fp_rounded ->
    eval_binop_pure bo (Tfloat_ f) (Tfloat_ f) (Tfloat_ f)
      (Vfloat f a) (Vfloat f b) (Vfloat f c).

#[local] Ltac float_op_tac op :=
  cbv zeta; intros f a b Hr; apply bp_intro;
  by eapply bo_farith with (o := op).

Lemma eval_float_add : Hnf (eval_float_op (genv_abi σ) Badd (@float_value.add)).
Proof. float_op_tac (@float_value.add). Qed.
Lemma eval_float_sub : Hnf (eval_float_op (genv_abi σ) Bsub (@float_value.sub)).
Proof. float_op_tac (@float_value.sub). Qed.
Lemma eval_float_mul : Hnf (eval_float_op (genv_abi σ) Bmul (@float_value.mul)).
Proof. float_op_tac (@float_value.mul). Qed.
Lemma eval_float_div : Hnf (eval_float_op (genv_abi σ) Bdiv (@float_value.div)).
Proof. float_op_tac (@float_value.div). Qed.

Lemma eval_float_add_abi {info} {HA : GenvAbi σ info} : Hnf (eval_float_op info Badd (@float_value.add)).
Proof. destruct HA as [<-]. exact: eval_float_add. Qed.
Lemma eval_float_sub_abi {info} {HA : GenvAbi σ info} : Hnf (eval_float_op info Bsub (@float_value.sub)).
Proof. destruct HA as [<-]. exact: eval_float_sub. Qed.
Lemma eval_float_mul_abi {info} {HA : GenvAbi σ info} : Hnf (eval_float_op info Bmul (@float_value.mul)).
Proof. destruct HA as [<-]. exact: eval_float_mul. Qed.
Lemma eval_float_div_abi {info} {HA : GenvAbi σ info} : Hnf (eval_float_op info Bdiv (@float_value.div)).
Proof. destruct HA as [<-]. exact: eval_float_div. Qed.

Lemma eval_float_open : forall bo f v1 v2,
    match bo with Badd | Bsub | Bmul | Bdiv => True | _ => False end ->
    has_type_prop v1 (Tfloat_ f) ->
    has_type_prop v2 (Tfloat_ f) ->
    match abi.fp_arith (genv_abi σ) bo f with
    | abi.Fp_open => True
    | abi.Fp_rounded => v1 = Vfloat_open f \/ v2 = Vfloat_open f
    | abi.Fp_no_rule => False
    end ->
    eval_binop_pure bo (Tfloat_ f) (Tfloat_ f) (Tfloat_ f) v1 v2 (Vfloat_open f).
Proof. intros. apply bp_intro. by apply bo_farith_open. Qed.

Lemma eval_div : forall `{supports_arith ty} (a b : Z),
    b <> 0%Z ->
    has_type_prop (Vint a) ty ->
    has_type_prop (Vint b) ty ->
    let c := Z.quot a b in
    has_type_prop (Vint c) ty ->
    eval_binop_pure Bdiv ty ty ty (Vint a) (Vint b) (Vint c).
Proof.
  cbv zeta. intros ty Hs a b Hb0 Ha Hb Hc. apply bp_intro.
  eapply bo_div.
  - by apply supports_arith_erase.
  - done.
  - by apply ht_erase.
  - by apply ht_erase.
  - by apply ht_erase.
Qed.
Lemma eval_mod : forall `{supports_arith ty} (a b : Z),
    b <> 0%Z ->
    has_type_prop (Vint a) ty ->
    has_type_prop (Vint b) ty ->
    has_type_prop (Vint (Z.quot a b)) ty ->
    let c := Z.rem a b in
    eval_binop_pure Bmod ty ty ty (Vint a) (Vint b) (Vint c).
Proof.
  cbv zeta. intros ty Hs a b Hb0 Ha Hb Hq. apply bp_intro.
  eapply bo_mod.
  - by apply supports_arith_erase.
  - done.
  - by apply ht_erase.
  - by apply ht_erase.
  - by apply ht_erase.
  - apply ht_erase. by apply has_type_rem.
Qed.

Let eval_int_bitwise_op (bo : BinOp) (o : Z -> Z -> Z) : Prop :=
  forall ty (_ : supports_arith ty) (a b : Z),
    has_type_prop (Vint a) ty ->
    has_type_prop (Vint b) ty ->
    let c := o a b in (* note that bitwise operators respect bounds *)
    eval_binop_pure bo ty ty ty (Vint a) (Vint b) (Vint c).

#[local] Ltac bitwise_tac op Hsh :=
  cbv zeta; intros ty Hs a b Ha Hb; apply bp_intro;
  eapply bo_bitwise with (o := op);
  [ done | by apply supports_arith_erase | by apply ht_erase | by apply ht_erase
  | apply ht_erase; apply has_type_bitwise; try done;
    [ exact Hsh
    | intros ?? [-> | ->] [-> | ->]; vm_compute; auto ] ].

Lemma eval_or : Hnf (eval_int_bitwise_op Bor Z.lor).
Proof. bitwise_tac Z.lor Z.shiftr_lor. Qed.
Lemma eval_and : Hnf (eval_int_bitwise_op Band Z.land).
Proof. bitwise_tac Z.land Z.shiftr_land. Qed.
Lemma eval_xor : Hnf (eval_int_bitwise_op Bxor Z.lxor).
Proof. bitwise_tac Z.lxor Z.shiftr_lxor. Qed.
Arguments eval_or _ {_} _ _ _ _.
Arguments eval_and _ {_} _ _ _ _.
Arguments eval_xor _ {_} _ _ _ _.

Lemma eval_shl : forall ty `{supports_arith ty_by} w sgn (a b : Z),
    arith_as ty = Some (w, sgn) ->
    (0 <= b < int_rank.bitsN (genv_abi σ) w)%Z ->
    (if lang_version.le lang_version.Cpp20 (language_version tu) then True
     else match sgn with
          | Signed => (0 <= a)%Z /\
              has_type_prop (Vint (Z.shiftl a b)) (Tnum w Unsigned)
          | Unsigned => True
          end) ->
    has_type_prop (Vint a) ty ->
    has_type_prop (Vint b) ty_by ->
    let c := match sgn with
             | Signed => to_signed (int_rank.bitsize (genv_abi σ) w) (Z.shiftl a b)
             | Unsigned => trim (int_rank.bitsN (genv_abi σ) w) (Z.shiftl a b)
             end in
    has_type_prop (Vint c) ty ->
    eval_binop_pure Bshl ty ty_by ty (Vint a) (Vint b) (Vint c).
Proof.
  cbv zeta. intros ty ty_by Hs w sgn a b Har Hbw Hv Ha Hb Hc. apply bp_intro.
  eapply bo_shl.
  - by apply supports_arith_erase.
  - by rewrite arith_as_erase.
  - exact Hbw.
  - exact Hv.
  - by apply ht_erase.
  - by apply ht_erase.
  - reflexivity.
  - by apply ht_erase.
Qed.
Lemma eval_shl_abi ty `{supports_arith ty_by} w {info} {HA : GenvAbiFor σ w info} sgn (a b : Z) :
    arith_as ty = Some (w, sgn) ->
    (0 <= b < int_rank.bitsN info w)%Z ->
    (if lang_version.le lang_version.Cpp20 (language_version tu) then True
     else match sgn with
          | Signed => (0 <= a)%Z /\
              has_type_prop (Vint (Z.shiftl a b)) (Tnum w Unsigned)
          | Unsigned => True
          end) ->
    has_type_prop (Vint a) ty ->
    has_type_prop (Vint b) ty_by ->
    let c := match sgn with
             | Signed => to_signed (int_rank.bitsize info w) (Z.shiftl a b)
             | Unsigned => trim (int_rank.bitsN info w) (Z.shiftl a b)
             end in
    has_type_prop (Vint c) ty ->
    eval_binop_pure Bshl ty ty_by ty (Vint a) (Vint b) (Vint c).
Proof. destruct HA as [[<-]]. exact: eval_shl. Qed.

Lemma eval_shr : forall ty `{supports_arith ty_by} w sgn (a b : Z),
    arith_as ty = Some (w, sgn) ->
    (0 <= b < int_rank.bitsN (genv_abi σ) w)%Z ->
    (if lang_version.le lang_version.Cpp20 (language_version tu) then True
     else (0 <= a)%Z) ->
    has_type_prop (Vint a) ty ->
    has_type_prop (Vint b) ty_by ->
    let c := match sgn with
             | Signed => Z.shiftr a b
             | Unsigned => trim (int_rank.bitsN (genv_abi σ) w) (Z.shiftr a b)
             end in
    has_type_prop (Vint c) ty ->
    eval_binop_pure Bshr ty ty_by ty (Vint a) (Vint b) (Vint c).
Proof.
  cbv zeta. intros ty ty_by Hs w sgn a b Har Hbw Hv Ha Hb Hc. apply bp_intro.
  eapply bo_shr.
  - by apply supports_arith_erase.
  - by rewrite arith_as_erase.
  - exact Hbw.
  - exact Hv.
  - by apply ht_erase.
  - by apply ht_erase.
  - reflexivity.
  - by apply ht_erase.
Qed.
Lemma eval_shr_abi ty `{supports_arith ty_by} w {info} {HA : GenvAbiFor σ w info} sgn (a b : Z) :
    arith_as ty = Some (w, sgn) ->
    (0 <= b < int_rank.bitsN info w)%Z ->
    (if lang_version.le lang_version.Cpp20 (language_version tu) then True
     else (0 <= a)%Z) ->
    has_type_prop (Vint a) ty ->
    has_type_prop (Vint b) ty_by ->
    let c := match sgn with
             | Signed => Z.shiftr a b
             | Unsigned => trim (int_rank.bitsN info w) (Z.shiftr a b)
             end in
    has_type_prop (Vint c) ty ->
    eval_binop_pure Bshr ty ty_by ty (Vint a) (Vint b) (Vint c).
Proof. destruct HA as [[<-]]. exact: eval_shr. Qed.

Class supports_rel (ty : type) : Prop :=
{ _ : supports_arith ty \/
      match drop_qualifiers ty with
      | Tfloat_ _ => True
      | Tenum _ => True
      | _ => False
      end }.

#[global] Instance: supports_rel Tint.
Proof. constructor; left; refine _. Qed.
#[global] Instance: supports_rel Tuint.
Proof. constructor; left; refine _. Qed.
#[global] Instance: supports_rel Tlong.
Proof. constructor; left; refine _. Qed.
#[global] Instance: supports_rel Tulong.
Proof. constructor; left; refine _. Qed.
#[global] Instance: supports_rel Tlonglong.
Proof. constructor; left; refine _. Qed.
#[global] Instance: supports_rel Tulonglong.
Proof. constructor; left; refine _. Qed.
#[global] Instance: supports_rel Tint128_t.
Proof. constructor; left; refine _. Qed.
#[global] Instance: supports_rel Tuint128_t.
Proof. constructor; left; refine _. Qed.
#[global] Instance: forall nm, supports_rel (Tenum nm).
Proof. constructor; right; exact I. Qed.
#[global] Instance: forall f, supports_rel (Tfloat_ f).
Proof. constructor; right; exact I. Qed.

Definition relop_result_type (ty : type) : Prop :=
  match ty with
  | Tint (* this is literally the type `int`, *not* any numeric type *)
  | Tbool => True
  | _ => False
  end.

Definition b2i (b : bool) : Z := if b then 1 else 0.

#[local] Definition eval_int_rel_op (o : Z -> Z -> Prop) {RD : RelDecision o} (bo : BinOp) : Prop :=
  forall ty (_ : supports_rel ty) ty' (av bv : Z),
    let a := Vint av in
    let b := Vint bv in
    relop_result_type ty' ->
    has_type_prop a ty ->
    has_type_prop b ty ->
    eval_binop_pure bo ty ty ty' a b (Vbool $ bool_decide (o av bv)).

#[local] Ltac int_rel_tac op :=
  cbv zeta; intros ty [Hs] ty' av bv Hr Ha Hb; apply bp_intro;
  eapply bo_rel with (o := op);
  [ done | by apply rel_ok_erase | rewrite (relop_ok_erase ty' Hr); exact Hr
  | by apply ht_erase | by apply ht_erase ].

Lemma eval_eq : Hnf (eval_int_rel_op eq Beq).
Proof. int_rel_tac (@eq Z). Qed.
Lemma eval_neq : Hnf (eval_int_rel_op (fun a b => a <> b) (RD:=ltac:(red; refine _)) Bneq).
Proof. int_rel_tac (fun a b : Z => a <> b). Qed.
Lemma eval_lt : Hnf (eval_int_rel_op Z.lt Blt).
Proof. int_rel_tac Z.lt. Qed.
Lemma eval_gt : Hnf (eval_int_rel_op Z.gt Bgt).
Proof. int_rel_tac Z.gt. Qed.
Lemma eval_le : Hnf (eval_int_rel_op Z.le Ble).
Proof. int_rel_tac Z.le. Qed.
Lemma eval_ge : Hnf (eval_int_rel_op Z.ge Bge).
Proof. int_rel_tac Z.ge. Qed.
Arguments eval_eq _ {_}.
Arguments eval_neq _ {_}.
Arguments eval_lt _ {_}.
Arguments eval_le _ {_}.
Arguments eval_gt _ {_}.
Arguments eval_ge _ {_}.

#[local] Definition eval_float_rel_op (info : abi.t)
    (o : forall f, float_type.car f -> float_type.car f -> bool) (bo : BinOp) : Prop :=
  forall f ty' (av bv : float_type.car f),
    abi.fp_compares info = true ->
    relop_result_type ty' ->
    eval_binop_pure bo (Tfloat_ f) (Tfloat_ f) ty'
      (Vfloat f av) (Vfloat f bv) (Vbool (o f av bv)).

#[local] Ltac float_rel_tac op :=
  intros f ty' av bv Hc Hr; apply bp_intro;
  eapply bo_frel with (o := op);
  [ done | done | rewrite (relop_ok_erase ty' Hr); exact Hr ].

Lemma eval_float_eq  : Hnf (eval_float_rel_op (genv_abi σ) (@float_value.eqb) Beq).
Proof. float_rel_tac (@float_value.eqb). Qed.
Lemma eval_float_neq : Hnf (eval_float_rel_op (genv_abi σ) (@float_value.neqb) Bneq).
Proof. float_rel_tac (@float_value.neqb). Qed.
Lemma eval_float_lt  : Hnf (eval_float_rel_op (genv_abi σ) (@float_value.ltb) Blt).
Proof. float_rel_tac (@float_value.ltb). Qed.
Lemma eval_float_gt  : Hnf (eval_float_rel_op (genv_abi σ) (@float_value.gtb) Bgt).
Proof. float_rel_tac (@float_value.gtb). Qed.
Lemma eval_float_le  : Hnf (eval_float_rel_op (genv_abi σ) (@float_value.leb) Ble).
Proof. float_rel_tac (@float_value.leb). Qed.
Lemma eval_float_ge  : Hnf (eval_float_rel_op (genv_abi σ) (@float_value.geb) Bge).
Proof. float_rel_tac (@float_value.geb). Qed.
Lemma eval_float_eq_abi {info} {HA : GenvAbi σ info} : Hnf (eval_float_rel_op info (@float_value.eqb) Beq).
Proof. destruct HA as [<-]. exact: eval_float_eq. Qed.
Lemma eval_float_neq_abi {info} {HA : GenvAbi σ info} : Hnf (eval_float_rel_op info (@float_value.neqb) Bneq).
Proof. destruct HA as [<-]. exact: eval_float_neq. Qed.
Lemma eval_float_lt_abi {info} {HA : GenvAbi σ info} : Hnf (eval_float_rel_op info (@float_value.ltb) Blt).
Proof. destruct HA as [<-]. exact: eval_float_lt. Qed.
Lemma eval_float_gt_abi {info} {HA : GenvAbi σ info} : Hnf (eval_float_rel_op info (@float_value.gtb) Bgt).
Proof. destruct HA as [<-]. exact: eval_float_gt. Qed.
Lemma eval_float_le_abi {info} {HA : GenvAbi σ info} : Hnf (eval_float_rel_op info (@float_value.leb) Ble).
Proof. destruct HA as [<-]. exact: eval_float_le. Qed.
Lemma eval_float_ge_abi {info} {HA : GenvAbi σ info} : Hnf (eval_float_rel_op info (@float_value.geb) Bge).
Proof. destruct HA as [<-]. exact: eval_float_ge. Qed.

Lemma eval_eq_nullptr :
  forall rty,
  relop_result_type rty ->
  eval_binop_pure Beq Tnullptr Tnullptr rty (Vptr PTRS_INTF_AXIOM.nullptr) (Vptr PTRS_INTF_AXIOM.nullptr) (Vbool true).
Proof.
  intros rty Hr. apply bp_intro. apply bo_eq_nullptr.
  rewrite (relop_ok_erase rty Hr). exact Hr.
Qed.
Lemma eval_neq_nullptr :
  forall rty,
  relop_result_type rty ->
  eval_binop_pure Bneq Tnullptr Tnullptr rty (Vptr PTRS_INTF_AXIOM.nullptr) (Vptr PTRS_INTF_AXIOM.nullptr) (Vbool false).
Proof.
  intros rty Hr. apply bp_intro. apply bo_neq_nullptr.
  rewrite (relop_ok_erase rty Hr). exact Hr.
Qed.

End operator_axioms.
End OPERATOR_PURE_MODEL.

(** ** Properties of the model that [model/opsem] assumes *)
Section model_properties.
  Context {σ : genv}.

  (** The operator part of [MachineDet] ([m_unop_det], and the
      [eval_binop_pure] case of [m_binop_det]). *)
  Lemma eval_unop_det tu o t1 t v r1 r2 :
    OPERATOR_PURE_MODEL.eval_unop tu o t1 t v r1 ->
    OPERATOR_PURE_MODEL.eval_unop tu o t1 t v r2 ->
    r1 = r2.
  Proof. apply OPERATOR_PURE_MODEL.unop_ok_det. Qed.

  Lemma eval_binop_pure_det tu o t1 t2 t v1 v2 r1 r2 :
    OPERATOR_PURE_MODEL.eval_binop_pure tu o t1 t2 t v1 v2 r1 ->
    OPERATOR_PURE_MODEL.eval_binop_pure tu o t1 t2 t v1 v2 r2 ->
    r1 = r2.
  Proof. apply OPERATOR_PURE_MODEL.binop_ok_det. Qed.

  (** [OperatorMono] *)
  Lemma eval_unop_mono tu tu' o t1 t v v' :
    sub_module tu tu' ->
    OPERATOR_PURE_MODEL.eval_unop tu o t1 t v v' ->
    OPERATOR_PURE_MODEL.eval_unop tu' o t1 t v v'.
  Proof. done. Qed.

  Lemma eval_binop_pure_mono tu tu' o t1 t2 t v1 v2 v' :
    sub_module tu tu' ->
    OPERATOR_PURE_MODEL.eval_binop_pure tu o t1 t2 t v1 v2 v' ->
    OPERATOR_PURE_MODEL.eval_binop_pure tu' o t1 t2 t v1 v2 v'.
  Proof.
    intros [_ _ _ Habi].
    have Hv : language_version tu' = language_version tu
      by rewrite /language_version Habi.
    by rewrite /OPERATOR_PURE_MODEL.eval_binop_pure Hv.
  Qed.

  (** [OperatorPtr] *)
  Lemma eval_binop_pure_nonptr tu o t1 t2 t v1 v2 v' t' :
    OPERATOR_PURE_MODEL.eval_binop_pure tu o t1 t2 t v1 v2 v' ->
    drop_qualifiers t <> Tptr t'.
  Proof.
    intros H Hd.
    apply (OPERATOR_PURE_MODEL.binop_ok_nonptr _ _ _ _ _ _ _ _ (erase_qualifiers t') H).
    by rewrite -(erase_drop_qualifiers t) Hd.
  Qed.

  (** No operand of a pure operator has a pointer type. Thus this model has
      no pure pointer difference and no pure pointer comparison. *)
  Lemma eval_binop_pure_nonptr_args tu o t1 t2 t v1 v2 v' t' :
    OPERATOR_PURE_MODEL.eval_binop_pure tu o t1 t2 t v1 v2 v' ->
    drop_qualifiers t1 <> Tptr t' /\ drop_qualifiers t2 <> Tptr t'.
  Proof.
    intros H.
    have [H1 H2] := OPERATOR_PURE_MODEL.binop_ok_nonptr_args
      _ _ _ _ _ _ _ _ (erase_qualifiers t') H.
    split; intros Hd; [apply H1|apply H2].
    - by rewrite -(erase_drop_qualifiers t1) Hd.
    - by rewrite -(erase_drop_qualifiers t2) Hd.
  Qed.
End model_properties.
