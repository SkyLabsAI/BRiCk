(*
 * Copyright (c) 2020-23 BlueRock Security, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)
(**
   Semantics of arithmetic operators on primitives.
   This does not include the semantics of pointer operations because they
   require side conditions on the abstract machine state.
 *)

Require Import skylabs.prelude.base.
Require Import skylabs.prelude.numbers.
Require Export skylabs.prelude.arith.operator.
Require Import skylabs.lang.cpp.syntax.
Require Import skylabs.lang.cpp.semantics.values.

#[local] Open Scope Z_scope.

(* [arith_as ty] returns [Some (sz, sgn)] if arithmetic operations are allowed on
   the type [ty] using the size [sz] and the signedness [sgn].
 *)
Definition arith_as (ty : type) : option (int_rank.t * signed) :=
  match drop_qualifiers ty with
  | Tnum sz sgn => if bool_decide (int_rank.t_le int_rank.Iint sz) then Some (sz, sgn) else None
  | _ => None
  end.

Class supports_arith (ty : type) : Prop :=
  { _ : arith_as ty <> None }.

Class supports_float_arith (ty : type) : Prop :=
  { _ : match drop_qualifiers ty with Tfloat_ _ => True | _ => False end }.

#[global] Instance: supports_arith Tint.
Proof. constructor; compute; congruence. Qed.
#[global] Instance: supports_arith Tuint.
Proof. constructor; compute; congruence. Qed.
#[global] Instance: supports_arith Tlong.
Proof. constructor; compute; congruence. Qed.
#[global] Instance: supports_arith Tulong.
Proof. constructor; compute; congruence. Qed.
#[global] Instance: supports_arith Tlonglong.
Proof. constructor; compute; congruence. Qed.
#[global] Instance: supports_arith Tulonglong.
Proof. constructor; compute; congruence. Qed.
#[global] Instance: supports_arith Tint128_t.
Proof. constructor; compute; congruence. Qed.
#[global] Instance: supports_arith Tuint128_t.
Proof. constructor; compute; congruence. Qed.
#[global] Instance: forall f, supports_float_arith (Tfloat_ f).
Proof. constructor; exact I. Qed.

Succeed Example supports_arith_long : supports_arith Tlong := _.
Succeed Example supports_arith_ulong : supports_arith Tulong := _.

Module Type OPERATOR_INTF_FUNCTOR
  (Import P : PTRS_INTF)
  (Import INTF : VALUES_INTF_FUNCTOR PTRS_INTF_AXIOM).
  (** * Operator semantics

      To support implementation-defined semantics and semantics that differs
      (usually by removing undefined behavior) between language versions,
      we expose these as relations, though they could also be exposed as
      partial functions.
   *)

  (** [eval_unop tu op argT resT arg res] holds when evaluating
      [op] on [arg] (such that [has_type_prop arg argT]) result in [res]
      (and [has_type_prop res resT]).

      NOTE: the reasoning principles for [eval_unop] require that
            the values are well-typed.
   *)
  Parameter eval_unop : forall {σ : genv},
      translation_unit -> UnOp -> forall (argT resT : type) (arg res : val), Prop.

  Axiom eval_unop_pure_well_typed : forall `{MOD : tu ⊧ σ} uo ty1 ty2 v1 v2,
      eval_unop tu uo ty1 ty2 v1 v2 ->
      has_type_prop v1 ty1 /\ has_type_prop v2 ty2.

  (** [eval_binop_pure tu op lhsT rhsT resultT lhsV rhsV resultV] holds when
      evaluating [lhsV `op` rhsV] (such that [has_type_prop lhsV lhsT] and
      [has_type_prop rhsV rhsT]) results in [resultT] (and
      [has_type_prop resultV resultT]).

      NOTE: the reasoning principles for [eval_binop_pure] require that
            the values are well-typed.
   *)
  Parameter eval_binop_pure : forall `{σ : genv},
      translation_unit -> BinOp -> forall (lhsT rhsT resT : type) (lhs rhs res : val), Prop.

  Axiom eval_binop_pure_well_typed : forall `{MOD : tu ⊧ σ} bo ty1 ty2 ty3 v1 v2 v3,
      eval_binop_pure tu bo ty1 ty2 ty3 v1 v2 v3 ->
      has_type_prop v1 ty1 /\ has_type_prop v2 ty2 /\ has_type_prop v3 ty3.

  Axiom eval_binop_pure_erase_all :
    forall
      `{σ : genv} (tu : translation_unit) (b : BinOp)
      (lhsT rhsT resT : type) (lhs rhs res : val),
      eval_binop_pure tu b (erase_qualifiers lhsT) (erase_qualifiers rhsT) (erase_qualifiers resT) lhs rhs res <->
      eval_binop_pure tu b lhsT rhsT resT lhs rhs res.

Section operator_axioms.
  Context {σ : genv} (tu : translation_unit).
  #[local] Notation eval_unop := (eval_unop tu).
  #[local] Notation eval_binop_pure := (eval_binop_pure tu).

(** * Unary Operators *)

(* The builtin unary `!` operator logically negates its argument, i.e. `true` -> `false` and
   `false` -> `true`.
   https://eel.is/c++draft/expr.unary.op#9
 *)
Axiom eval_not_bool : forall a,
    eval_unop Unot Tbool Tbool (Vbool a) (Vbool (negb a)).

Axiom eval_not_float : forall ft (a : float_type.car ft),
    eval_unop Unot (Tfloat_ ft) Tbool
      (Vfloat ft a) (Vbool (negb (float_value.is_true a))).

(* The builtin unary `~` operator computes the bitwise negation of the operator
   https://eel.is/c++draft/expr.unary.op#10

   NOTE [Z.lnot a = -1 - a]

   The premise on [a] is necessary: [eval_unop_pure_well_typed] concludes
   that the argument is well typed, and at an unsigned type an argument out
   of range has a result in range ([bitFlipZU 32 (2^32) = 2^32 - 1]).
 *)
Axiom eval_unop_not : forall w (sgn : signed) (a : Z),
    let b := match sgn with
             | Signed => -1 - a
             | Unsigned => bitFlipZU (int_rank.bitsN (genv_abi σ) w) a
             end in
    has_type_prop (Vint a) (Tnum w sgn) ->
    has_type_prop (Vint b) (Tnum w sgn) ->
    eval_unop Ubnot (Tnum w sgn) (Tnum w sgn)
              (Vint a) (Vint b).
(** [eval_unop_not_abi] is the axiom [eval_unop_not] with the ABI from
    [GenvAbiFor]. *)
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

(* The builtin unary `+` operator is the identity on arithmetic types.
   https://eel.is/c++draft/expr.unary.op#7
 *)
Axiom eval_plus_int : forall `{supports_arith ty} a,
    has_type_prop (Vint a) ty ->
    eval_unop Uplus ty ty (Vint a) (Vint a).
Axiom eval_plus_float : forall f a,
    eval_unop Uplus (Tfloat_ f) (Tfloat_ f) (Vfloat f a) (Vfloat f a).

(* The builtin unary `-` operator calculates the negative of its
   promoted operand. For unsigned a, the value of -a is 2^b -a, where b
   is the number of bits after promotion.
   https://eel.is/c++draft/expr.unary.op#8
 *)
Axiom eval_minus_int : forall ty a c,
    has_type_prop (Vint a) ty ->
    match arith_as ty with
    | Some (_, Signed) => c = 0 - a
    | Some (w, Unsigned) => c = trim (int_rank.bitsN (genv_abi σ) w) (0 - a)
    | None => False
    end ->
    has_type_prop (Vint c) ty ->
    eval_unop Uminus ty ty (Vint a) (Vint c).
(** [eval_minus_int_abi] is the axiom [eval_minus_int] with the ABI from [GenvAbi]. *)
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
(** If the operand is a NaN, the bits of the result are not specified. This axiom
    gives one NaN; [wp_operand_unop] adds the other ones with [float_result]. *)
Axiom eval_minus_float : forall f a,
    abi.fp_compares (genv_abi σ) = true ->
    eval_unop Uminus (Tfloat_ f) (Tfloat_ f)
      (Vfloat f a) (Vfloat f (float_value.opp a)).
Lemma eval_minus_float_abi {info} {HA : GenvAbi σ info} : forall f a,
    abi.fp_compares info = true ->
    eval_unop Uminus (Tfloat_ f) (Tfloat_ f)
      (Vfloat f a) (Vfloat f (float_value.opp a)).
Proof. destruct HA as [<-]. exact: eval_minus_float. Qed.
Axiom eval_plus_float_open : forall f,
    eval_unop Uplus (Tfloat_ f) (Tfloat_ f) (Vfloat_open f) (Vfloat_open f).
Axiom eval_minus_float_open : forall f,
    eval_unop Uminus (Tfloat_ f) (Tfloat_ f) (Vfloat_open f) (Vfloat_open f).

(** * Binary Operators *)

(** ** Arithmetic Operators

    (includes: `+`, `-`, `*`, `/`, and `%`)
    These are type homogeneous, i.e. both arguments must be the same type.
    Further, these operations only apply to arithmetic types with rank
    greater than or equal to `int`.

    NOTE: Integral conversions will occur outside of [eval_binop_pure] to
          make the arguments homogeneous.
 *)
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

Axiom eval_add : Hnf (eval_int_op (genv_abi σ) Badd Z.add).
Axiom eval_sub : Hnf (eval_int_op (genv_abi σ) Bsub Z.sub).
Axiom eval_mul : Hnf (eval_int_op (genv_abi σ) Bmul Z.mul).
(** [eval_add_abi], [eval_sub_abi] and [eval_mul_abi] are the axioms
    [eval_add], [eval_sub] and [eval_mul] with the ABI from [GenvAbi]. *)
Lemma eval_add_abi {info} {HA : GenvAbi σ info} : Hnf (eval_int_op info Badd Z.add).
Proof. destruct HA as [<-]. exact: eval_add. Qed.
Lemma eval_sub_abi {info} {HA : GenvAbi σ info} : Hnf (eval_int_op info Bsub Z.sub).
Proof. destruct HA as [<-]. exact: eval_sub. Qed.
Lemma eval_mul_abi {info} {HA : GenvAbi σ info} : Hnf (eval_int_op info Bmul Z.mul).
Proof. destruct HA as [<-]. exact: eval_mul. Qed.

(** Floating arithmetic uses the same built-in operator clauses as integral
    arithmetic after the usual arithmetic conversions
    (<https://eel.is/c++draft/expr.add#4>,
    <https://eel.is/c++draft/expr.mul#1>). The arithmetic operations are
    implemented by [float_value] using Flocq's binary IEEE operators.

    The ABI says if the compiler rounds the result of each operation
    ([abi.fp_arith]).

    If the result is a NaN, its bits are not specified. These axioms give one
    NaN; the rules that use them ([wp_operand_binop], [wp_lval_bop_assign]) add
    the other ones with [float_result].
 *)
Let eval_float_op (info : abi.t) (bo : BinOp)
    (o : forall f, float_type.car f -> float_type.car f -> float_type.car f) : Prop :=
  forall f (a b : float_type.car f),
    let c := o f a b in
    abi.fp_arith info bo f = abi.Fp_rounded ->
    eval_binop_pure bo (Tfloat_ f) (Tfloat_ f) (Tfloat_ f)
      (Vfloat f a) (Vfloat f b) (Vfloat f c).

Axiom eval_float_add : Hnf (eval_float_op (genv_abi σ) Badd (@float_value.add)).
Axiom eval_float_sub : Hnf (eval_float_op (genv_abi σ) Bsub (@float_value.sub)).
Axiom eval_float_mul : Hnf (eval_float_op (genv_abi σ) Bmul (@float_value.mul)).
Axiom eval_float_div : Hnf (eval_float_op (genv_abi σ) Bdiv (@float_value.div)).

(** [eval_float_add_abi] and the others are the axioms [eval_float_add], ... with
    the ABI from [GenvAbi]. *)
Lemma eval_float_add_abi {info} {HA : GenvAbi σ info} : Hnf (eval_float_op info Badd (@float_value.add)).
Proof. destruct HA as [<-]. exact: eval_float_add. Qed.
Lemma eval_float_sub_abi {info} {HA : GenvAbi σ info} : Hnf (eval_float_op info Bsub (@float_value.sub)).
Proof. destruct HA as [<-]. exact: eval_float_sub. Qed.
Lemma eval_float_mul_abi {info} {HA : GenvAbi σ info} : Hnf (eval_float_op info Bmul (@float_value.mul)).
Proof. destruct HA as [<-]. exact: eval_float_mul. Qed.
Lemma eval_float_div_abi {info} {HA : GenvAbi σ info} : Hnf (eval_float_op info Bdiv (@float_value.div)).
Proof. destruct HA as [<-]. exact: eval_float_div. Qed.

(** An operation gives [Vfloat_open] if the compiler can round it in more than
    one way ([abi.fp_arith]), or if an operand is [Vfloat_open]. *)
Axiom eval_float_open : forall bo f v1 v2,
    match bo with Badd | Bsub | Bmul | Bdiv => True | _ => False end ->
    has_type_prop v1 (Tfloat_ f) ->
    has_type_prop v2 (Tfloat_ f) ->
    match abi.fp_arith (genv_abi σ) bo f with
    | abi.Fp_open => True
    | abi.Fp_rounded => v1 = Vfloat_open f \/ v2 = Vfloat_open f
    | abi.Fp_no_rule => False
    end ->
    eval_binop_pure bo (Tfloat_ f) (Tfloat_ f) (Tfloat_ f) v1 v2 (Vfloat_open f).

(* The binary operator / divides the first operand by the second, after usual
   arithmetic conversions.
   The quotient is truncated towards zero (fractional part is discarded),
   since C++11.
   If the second operand is zero, the behavior is undefined.
   If the quotient is not representable, then the behavior is undefined.

   See https://eel.is/c++draft/expr.mul#4
 *)
Axiom eval_div : forall `{supports_arith ty} (a b : Z),
    b <> 0%Z ->
    has_type_prop (Vint a) ty ->
    has_type_prop (Vint b) ty ->
    let c := Z.quot a b in
    has_type_prop (Vint c) ty ->
    eval_binop_pure Bdiv ty ty ty (Vint a) (Vint b) (Vint c).
Axiom eval_mod : forall `{supports_arith ty} (a b : Z),
    b <> 0%Z ->
    has_type_prop (Vint a) ty ->
    has_type_prop (Vint b) ty ->
    has_type_prop (Vint (Z.quot a b)) ty ->
    let c := Z.rem a b in
    eval_binop_pure Bmod ty ty ty (Vint a) (Vint b) (Vint c).

(** ** bitwise operators

    (includes: `&`, `|`, and `^`)
    These are type homogeneous, i.e. both arguments must be the same type.
    Further, these operations only apply to arithmetic types with rank
    greater than or equal to `int`.

    NOTE: Integral conversions will occur outside of [eval_binop_pure] to
          make the arguments homogeneous.

 *)
Let eval_int_bitwise_op (bo : BinOp) (o : Z -> Z -> Z) : Prop :=
  forall ty (_ : supports_arith ty) (a b : Z),
    has_type_prop (Vint a) ty ->
    has_type_prop (Vint b) ty ->
    let c := o a b in (* note that bitwise operators respect bounds *)
    eval_binop_pure bo ty ty ty (Vint a) (Vint b) (Vint c).

(* bitwise(logical) operators *)
Axiom eval_or : Hnf (eval_int_bitwise_op Bor Z.lor).
Axiom eval_and : Hnf (eval_int_bitwise_op Band Z.land).
Axiom eval_xor : Hnf (eval_int_bitwise_op Bxor Z.lxor).
Arguments eval_or _ {_} _ _ _ _.
Arguments eval_and _ {_} _ _ _ _.
Arguments eval_xor _ {_} _ _ _ _.


(** ** Shifting Operators

    (includes: `<<` and `>>`)
    Note that these are *not* homogeneous but boths sides must still be
    arithmetic types. The result type is always the type of the left-hand-side.
 *)

(** Shift counts are always bounded by the width of the promoted left
    operand. Before C++20, signed left shifts additionally require a
    nonnegative operand and a product representable in the corresponding
    unsigned type. We use the two's-complement conversion for that product
    (the implementation-defined case in C++14/17).

    Since C++20, left shifts are defined modulo 2^N for both signednesses,
    and signed right shifts round towards negative infinity. We leave
    negative signed right shifts unsupported before C++20, where their
    result is implementation-defined. *)
Axiom eval_shl : forall ty `{supports_arith ty_by} w sgn (a b : Z),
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
(** [eval_shl_abi] is the axiom [eval_shl] with the ABI from [GenvAbiFor]. *)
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

Axiom eval_shr : forall ty `{supports_arith ty_by} w sgn (a b : Z),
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
(** [eval_shr_abi] is the axiom [eval_shr] with the ABI from [GenvAbiFor]. *)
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

(** ** comparison operators

    (includes: `<`, `<=`, `==`, `!=`, `>=`, `>`, and `<=>`)
    These are type-homogeneous on inputs and have an output
    of either `bool` (in C++) or `int` (in C).
 *)

(** Relational comparisons are allowed on *scoped* enumerations
    in addition to integral types. We relax this to also allow
    comparisons on unscoped enumerations.

    This is safe because the dynamic semantics of comparison is
    defined the same way as it is on the underlying type.

    In addition, the BRiCk AST explicitly contains the conversions
    for unscoped enumerations, so, in practice, comparison of naked
    unscoped enumeration values will never occur.
 *)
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

(** [relop_result_type ty] holds on types [ty] that can be the result of a
    relational operator comparison, e.g. `==` or `<`.
    In C++ this is the type `bool`, in C this is the type `int`.

    NOTE: We rely on the AST to have the appropriate type for the language
          being used.
 *)
Definition relop_result_type (ty : type) : Prop :=
  match ty with
  | Tint (* this is literally the type `int`, *not* any numeric type *)
  | Tbool => True
  | _ => False
  end.

(* injection of [bool] into [Z]
 *)
Definition b2i (b : bool) : Z := if b then 1 else 0.

(* Integer conversions are used to compare unscoped enumeration types but not
   scoped ones. Therefore, we include comparisons on enum. The values are
   compared after integer conversion.

   Note that the [has_type_prop] facts guarantees that the enum is valid if [ty] is
   an enum.
 *)
#[local] Definition eval_int_rel_op (o : Z -> Z -> Prop) {RD : RelDecision o} (bo : BinOp) : Prop :=
  forall ty (_ : supports_rel ty) ty' (av bv : Z),
    let a := Vint av in
    let b := Vint bv in
    relop_result_type ty' ->
    has_type_prop a ty ->
    has_type_prop b ty ->
    eval_binop_pure bo ty ty ty' a b (Vbool $ bool_decide (o av bv)).

Axiom eval_eq : Hnf (eval_int_rel_op eq Beq).
Axiom eval_neq : Hnf (eval_int_rel_op (fun a b => a <> b) (RD:=ltac:(red; refine _)) Bneq).
Axiom eval_lt : Hnf (eval_int_rel_op Z.lt Blt).
Axiom eval_gt : Hnf (eval_int_rel_op Z.gt Bgt).
Axiom eval_le : Hnf (eval_int_rel_op Z.le Ble).
Axiom eval_ge : Hnf (eval_int_rel_op Z.ge Bge).
Arguments eval_eq _ {_}.
Arguments eval_neq _ {_}.
Arguments eval_lt _ {_}.
Arguments eval_le _ {_}.
Arguments eval_gt _ {_}.
Arguments eval_ge _ {_}.

(** C++ relational/equality operators use the usual arithmetic conversions
    before comparing arithmetic operands
    (<https://eel.is/c++draft/expr.rel#1>,
    <https://eel.is/c++draft/expr.eq#1>). For IEEE 754 / ISO/IEC/IEEE 60559
    floating-point values, NaN comparisons are unordered; ordered comparisons
    are false, equality is false, and inequality is true.
    [float_value.value_compare]
    reports unordered operands as [None], which gives exactly that behavior.
 *)
#[local] Definition eval_float_rel_op (info : abi.t)
    (o : forall f, float_type.car f -> float_type.car f -> bool) (bo : BinOp) : Prop :=
  forall f ty' (av bv : float_type.car f),
    abi.fp_compares info = true ->
    relop_result_type ty' ->
    eval_binop_pure bo (Tfloat_ f) (Tfloat_ f) ty'
      (Vfloat f av) (Vfloat f bv) (Vbool (o f av bv)).

Axiom eval_float_eq  : Hnf (eval_float_rel_op (genv_abi σ) (@float_value.eqb) Beq).
Axiom eval_float_neq : Hnf (eval_float_rel_op (genv_abi σ) (@float_value.neqb) Bneq).
Axiom eval_float_lt  : Hnf (eval_float_rel_op (genv_abi σ) (@float_value.ltb) Blt).
Axiom eval_float_gt  : Hnf (eval_float_rel_op (genv_abi σ) (@float_value.gtb) Bgt).
Axiom eval_float_le  : Hnf (eval_float_rel_op (genv_abi σ) (@float_value.leb) Ble).
Axiom eval_float_ge  : Hnf (eval_float_rel_op (genv_abi σ) (@float_value.geb) Bge).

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

(* Special cases for <decltype(nullptr)> because they are not generally comparable *)
Axiom eval_eq_nullptr :
  forall rty,
  relop_result_type rty ->
  eval_binop_pure Beq Tnullptr Tnullptr rty (Vptr PTRS_INTF_AXIOM.nullptr) (Vptr PTRS_INTF_AXIOM.nullptr) (Vbool true).
Axiom eval_neq_nullptr :
  forall rty,
  relop_result_type rty ->
  eval_binop_pure Bneq Tnullptr Tnullptr rty (Vptr PTRS_INTF_AXIOM.nullptr) (Vptr PTRS_INTF_AXIOM.nullptr) (Vbool false).


End operator_axioms.
End OPERATOR_INTF_FUNCTOR.

(* Collect all the axioms. *)

Module Export OPERATOR_INTF_AXIOM <: OPERATOR_INTF_FUNCTOR PTRS_INTF_AXIOM VALUES_INTF_AXIOM.
  Include OPERATOR_INTF_FUNCTOR PTRS_INTF_AXIOM VALUES_INTF_AXIOM.
End OPERATOR_INTF_AXIOM.
