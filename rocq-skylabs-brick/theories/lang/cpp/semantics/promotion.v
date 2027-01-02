(*
 * Copyright (c) 2020-2024 BlueRock Security, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)
(** * Type-level semantics of type promotions

    This captures the rules that C++ uses to promote values to integral types for
    the purposes of performing computation.

    This file contains *only* static-semantics, i.e. determining what casts should
    be performed. The dynamic semantics of casts is defined in [semantics/cast.v]
 *)

Require Import skylabs.prelude.base.
Require Import skylabs.prelude.numbers.
Require Export skylabs.prelude.arith.operator.
Require Import skylabs.lang.cpp.syntax.
Require Import skylabs.lang.cpp.semantics.values.

#[local] Open Scope Z_scope.

(** [underlying_type tu nm] is the type that underlies [Tenum nm].
 *)
Definition underlying_type (tu : translation_unit) (nm : globname) : option type :=
  match tu.(types) !! nm with
  | Some (Genum ty _ _) => Some $ drop_qualifiers ty
  | _ => None
  end.

(** [enum_value_range tu nm] is the range of the values of [Tenum nm] if its
    underlying type is not fixed (see [enum_range]).
 *)
Definition enum_value_range (tu : translation_unit) (nm : globname) : option (Z * Z) :=
  match tu.(types) !! nm with
  | Some (Genum _ _ r) => r
  | _ => None
  end.

(** [representation_type tu ty] is the type that underlies [ty] if [ty] is an [enum],
    otherwise, it is the orginal type.

    Note that if the [enum] is not defined in the translation unit, then the result
    it the original [enum].
 *)
Definition representation_type (tu : translation_unit) (ty : type) : type :=
  match drop_qualifiers ty with
  | Tenum nm as ty => default ty $ underlying_type tu nm
  | ty => ty
  end.

Lemma drop_qualifiers_underlying_type tu nm rty :
  underlying_type tu nm = Some rty ->
  drop_qualifiers rty = rty.
Proof.
  rewrite /underlying_type.
  case: (tu.(types) !! nm) => [[]|] // ty _ _ [<-].
  by rewrite drop_qualifiers_idemp.
Qed.

Lemma drop_qualifiers_representation_type tu ty :
  let rty := representation_type tu ty in
  drop_qualifiers rty = rty.
Proof.
  rewrite /representation_type. destruct (drop_qualifiers ty) eqn:E => //.
  2: { by rewrite -E drop_qualifiers_idemp. }
  rewrite /default/id. case E': underlying_type => [uty|//].
  exact: drop_qualifiers_underlying_type.
Qed.

Succeed Example underlying_int : forall tu, representation_type tu Tint = Tint :=
  ltac:(compute; auto).
Succeed Example underlying_int : forall tu, representation_type tu (Tconst Tint) = Tint :=
  ltac:(compute; auto).

(** [underlying_unqual_type tu ty] is the unqualified type that underlies [ty].

    This is the strip qualifiers function if [ty] is not an `enum`.

 *)
Definition underlying_unqual_type (tu : translation_unit) (ty : type) : type :=
  let '(cv, ty') := decompose_type ty in
  match ty' with
  | Tenum nm as ty =>
      match tu.(types) !! nm with
      | Some (Genum ty _ _) => ty
      | _ => ty'
      end
  | _ => ty'
  end.

Succeed Example underlying_int : forall tu, underlying_unqual_type tu (Tconst Tint) = Tint :=
  ltac:(compute; auto).

(* [fully_representable a b] is [true] if all (well-typed) values of [a] values of [b] *)
Definition fully_representable (info : abi.t) (a b : type) : bool :=
  let to_equiv ty :=
    match ty with
    | Tnum a b => Some $ integral_type.mk a b
    | Tchar_ ct => Some $ abi.equivalent_int_type info ct
    | _ => None
    end
  in
  let min ty := (fun '(integral_type.mk sz sgn) => int_rank.min_val info sz sgn) <$> to_equiv ty in
  let max ty := (fun '(integral_type.mk sz sgn) => int_rank.max_val info sz sgn) <$> to_equiv ty in
  match min a , min b , max a , max b with
  | Some an , Some bn , Some ax , Some bx =>
      bool_decide (bn <= an /\ ax <= bx)%Z
  | _ , _ , _ , _ => false
  end.

(* [first_representable ty ls] gets the first type in [ls] that is able to
   fully represent [ty]
 *)
Fixpoint first_representable (info : abi.t) (ty : type) (ls : list type) : option type :=
  match ls with
  | nil => None
  | l :: ls => if fully_representable info ty l then Some l else first_representable info ty ls
  end.

(** ** Integral Promotion
    This is used to promote a type to a type that supports arithmetic operators.
    For example, it converts types smaller than `int` to `int` (of some signedness).
    Because it converts `enum` types to integral types, it takes a concrete
    [translation_unit]. It also uses the ABI stored in that same translation
    unit, rather than the linked-program [genv], so these static computations
    reduce against a single source TU.

    The operation is partial for non-integral types, e.g. struct types.

    Note that integral promotion does *not* change the value in the C++ semantics;
    however, it does change from [Vchar] to an equivalent [Vint] in BRiCk's
    architecture-independent semantics.

    > A prvalue of an integer type other than `bool`, `char8_t`, `char16_t`,
    > `char32_t`, or `wchar_t` whose integer conversion rank ([conv.rank])
    > is less than the rank of `int` can be converted to a prvalue of type `int`
    > if int can represent all the values of the source type; otherwise, the
    > source prvalue can be converted to a prvalue of type `unsigned int`.

    <https://eel.is/c++draft/conv.prom>

 *)
Definition promote_integral (tu : translation_unit) (ty : type) : option type :=
  let info := tu.(abi) in
  let rty := representation_type tu ty in
  match rty with
    (* signed char or short can be converted to int *)
  | Tschar
  | Tshort => Some Tint
    (* unsigned char or unsigned short can be converted to int if it can hold its entire
        value range, and unsigned int otherwise *)
  | Tuchar
  | Tushort => Some $ if fully_representable info rty Tint then Tint else Tuint
  | Tnum _ _ => Some rty
  | Tchar =>
      Some $ let rty := if info.(abi.char_signed) is Signed then Tschar else Tuchar in
             if fully_representable info rty Tint then Tint else Tuint
  | Twchar
  | Tchar_ char_type.C8
  | Tchar_ char_type.C16
  | Tchar_ char_type.C32 =>
    (* wchar_t, char8_t (since C++20), char16_t, and char32_t
       (since C++11) can be converted to the first type from the
       following list able to hold their entire value range: int,
       unsigned int, long, unsigned long, long long,
       unsigned long long (since C++11) *)

      first_representable info rty [Tint;Tuint;Tlong;Tulong;Tlonglong;Tulonglong]
  | Tenum nm => None
      (* unreachable because of [underlying_type] and because the
          underlying type of an `enum` must be a fundamental type. *)
      (* an unscoped enumeration type whose underlying type
        is not fixed can be converted to the first type from the following
        list able to hold their entire value range: int, unsigned int, long,
        unsigned long, long long, or unsigned long long, extended integer
        types with higher conversion rank (in rank order, signed given
        preference over unsigned) (since C++11). If the value range is
        greater, no integral promotions apply;

        an unscoped enumeration type whose underlying type is
        fixed can be converted to its underlying type, and, if the
        underlying type is also subject to integral promotion, to the
        promoted underlying type. Conversion to the unpromoted underlying
        type is better for the purposes of overload resolution)

        NOTE: this only applies to `unscoped` enumerations; however, the
        program will never contain these sorts of implicit conversions for
        scoped enumerations, so we do not need to check this fact.
          *)
  | Tbool => Some Tint
  | Tptr _
  | Tref _
  | Trv_ref _
  | Tvoid
  | Tarray _ _
  | Tincomplete_array _
  | Tvariable_array _ _
  | Tnamed _
  | Tfunction _
  | Tmember_pointer _ _
  | Tfloat_ _
  | Tnullptr
  | Tarch _ _
  | Trealigned _ _ => None (* only object types are realigned *)
  | Tqualified _ _ => None (* unreachable *)
  | Tattributed _ _ => None
  | Tunsupported _ => None
  | Tpack_expansion _ | Tparam _
  | Tresult_param _
  | Tresult_global _
  | Tresult_parenlist _ _
  | Tresult_member_call _ _ _
  | Tresult_member _ _
  | Tresult_unop _ _
  | Tresult_binop _ _ _
  | Tdecltype _ (* ?? *)
  | Texprtype _ (* ?? *)
  | Tauto
  | Tresult_call _ _ => None
  end.

Goal forall tu, promote_integral tu Tchar = Some Tint.
Proof.
  intros. rewrite /promote_integral/=.
  destruct (abi.char_signed (abi tu)); done.
Succeed Qed. Abort.
Goal forall tu, promote_integral tu Twchar = Some (integral_type_to_type $ abi.equivalent_int_type (abi tu) char_type.Cwchar).
Proof.
  intros. rewrite /promote_integral/abi.equivalent_int_type/=.
  rewrite /fully_representable/=.
  destruct (abi.wchar_signed (abi tu)); done.
Succeed Qed. Abort.

(* Test cases *)
Succeed Example promote_short : forall {σ : genv} tu,
    promote_integral tu Tshort = Some Tint :=
  ltac:(compute; reflexivity).
Succeed Example promote_uchar : forall {σ : genv} tu,
    promote_integral tu Tuchar = Some Tint :=
  ltac:(compute; reflexivity).
Succeed Example promote_schar : forall {σ : genv} tu,
    promote_integral tu Tschar = Some Tint :=
  ltac:(compute; reflexivity).

(** ** Arithmetic Promotion
  This computes a "join" on the types of the two arguments to an arithmetic
  operator.

  https://eel.is/c++draft/expr.arith.conv#1.5

  (1.5) Otherwise, each operand is converted to a common type C. The integral
        promotion rules ([conv.prom]) are used to determine a type T1 and type
        T2 for each operand. Then the following rules are applied to determine
        C:
  (1.5.1) If T1 and T2 are the same type, C is that type.
  (1.5.2) Otherwise, if T1 and T2 are both signed integer types or are both
          unsigned integer types, C is the type with greater rank.
  (1.5.3) Otherwise, let U be the unsigned integer type and S be the signed
          integer type.
  (1.5.3.1) If U has rank greater than or equal to the rank of S, C is U.
  (1.5.3.2) Otherwise, if S can represent all of the values of U, C is S.
  (1.5.3.3) Otherwise, C is the unsigned integer type corresponding to S.

  The two tests of (1.5.3) are different by design:
  - (1.5.3.1) compares ranks, with "greater than or equal": [t_le ssz usz].
  - (1.5.3.2) is about values, not ranks. S has one sign bit. Thus S can
    represent all of the values of U if and only if U has strictly fewer
    bits than S: [bitsN info usz < bitsN info ssz].

  A smaller rank does not imply fewer bits. For example, [unsigned long] has
  a smaller rank than [long long], and both have 64 bits. Thus [long long]
  cannot represent all of the values of [unsigned long], and the result is
  [unsigned long long] (1.5.3.3). A comparison of ranks in (1.5.3.2) is
  always true after (1.5.3.1) fails; then (1.5.3.3) is dead.
  *)
Definition promote_arith (info : abi.t) (ty1 ty2 : type) : option type :=
  match ty1 , ty2 with
  | Tnum sz1 sgn1 , Tnum sz2 sgn2 =>
      if bool_decide (sgn1 = sgn2) then
        Some $ Tnum (int_rank.t_max sz1 sz2) sgn1
      else
        let (ssz, usz) := match sgn1 with
                          | Signed => (sz1, sz2)
                          | Unsigned => (sz2, sz1)
                          end
        in
        if bool_decide (int_rank.t_le ssz usz) then
          (* (1.5.3.1) *)
          Some $ Tnum usz Unsigned
        else if bool_decide (int_rank.bitsN info usz < int_rank.bitsN info ssz)%N then
          (* (1.5.3.2) *)
          Some $ Tnum ssz Signed
        else
          (* (1.5.3.3) *)
          Some $ Tnum ssz Unsigned
  | _ , _ => None
  end.

(* Test cases *)
Succeed Example promote_int_long : promote_arith abi.x64_linux Tint Tlong = Some Tlong := eq_refl.
Succeed Example promote_int_ulong : promote_arith abi.x64_linux Tint Tulong = Some Tulong := eq_refl.
Succeed Example promote_uint_long : promote_arith abi.x64_linux Tuint Tlong = Some Tlong := eq_refl.
Succeed Example promote_long_uint : promote_arith abi.x64_linux Tlong Tuint = Some Tlong := eq_refl.
Succeed Example promote_uint_longlong : promote_arith abi.x64_linux Tuint Tlonglong = Some Tlonglong := eq_refl.
Succeed Example promote_longlong_ulong : promote_arith abi.x64_linux Tlonglong Tulong = Some Tulonglong := eq_refl.
Succeed Example promote_ulong_longlong : promote_arith abi.x64_linux Tulong Tlonglong = Some Tulonglong := eq_refl.
(* On arm32, [long] has 32 bits: [long long] can represent [unsigned long]. *)
Succeed Example promote_ulong_longlong_arm32 :
  promote_arith abi.arm32_linux Tulong Tlonglong = Some Tlonglong := eq_refl.
Succeed Example promote_ulonglong_long : promote_arith abi.x64_linux Tulonglong Tlong = Some Tulonglong := eq_refl.
