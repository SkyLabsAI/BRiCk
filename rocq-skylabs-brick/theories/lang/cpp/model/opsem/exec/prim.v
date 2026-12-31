(*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)

(** * Executable primitive operations of the abstract machine

Claude (an AI model of Anthropic) wrote this file.

The machine of [machine.v] gives the operators, the conversions and the
builtin functions as relations ([m_unop], [m_binop], [m_integral], ...). This
file gives a function for each of them, for the runner ([run.v]). A function
gives one of three results ([xres]):

- [XOk a]: the relation holds for [a], if the operation and its operands are
  well typed as in the AST that cpp2v prints. The functions do not check
  the declared type of the result of an operator, the format of a
  floating-point operand, and the range of a pointer value at the type
  <<std::nullptr_t>> or at a reference type;
- [XUb why]: the relation has no result, and the reason [why] is undefined
  behavior of C++;
- [XUnsup why]: the function does not compute a result. The relation can have
  one.

The memory of the runner gives a raw byte ([Vraw]) for two kinds of bytes: an
indeterminate byte, and a byte of a pointer ([xbyte]). A byte that is an
integer is the related value [Vint] ([val_related]). An operator or a
conversion on a raw byte has no result: [val_related] relates no integer to
it. For an indeterminate byte this is undefined behavior; for a byte of a
pointer, and for the conversion of an indeterminate byte to <<std::byte>>,
the result is [XUnsup]. For the other values [val_related] is the
equality.

No lemma connects the functions to the relations yet. *)

Require Import skylabs.lang.cpp.logic.
Require Import skylabs.prelude.arith.builtins.
Require Import skylabs.lang.cpp.model.opsem.machine.

#[local] Open Scope Z_scope.
#[local] Open Scope pstring_scope.

(** ** Results *)

Variant xres (A : Type) : Type :=
| XOk (a : A)
| XUb (why : PrimString.string)
| XUnsup (why : PrimString.string).
#[global] Arguments XOk {_} _.
#[global] Arguments XUb {_} _.
#[global] Arguments XUnsup {_} _.

Definition xbind {A B} (x : xres A) (f : A -> xres B) : xres B :=
  match x with
  | XOk a => f a
  | XUb w => XUb w
  | XUnsup w => XUnsup w
  end.

Definition xmap {A B} (f : A -> B) (x : xres A) : xres B :=
  xbind x (fun a => XOk (f a)).

(** [None] becomes [XUnsup why]. *)
Definition xsome {A} (why : PrimString.string) (o : option A) : xres A :=
  match o with
  | Some a => XOk a
  | None => XUnsup why
  end.

(** [None] becomes [XUb why]. *)
Definition xdef {A} (why : PrimString.string) (o : option A) : xres A :=
  match o with
  | Some a => XOk a
  | None => XUb why
  end.

Declare Scope xres_scope.
Delimit Scope xres_scope with xres.
Notation "x ← y ;;; z" := (xbind y (fun x => z))
  (at level 20, y at level 100, z at level 200, only parsing) : xres_scope.
Notation "' x ← y ;;; z" := (xbind y (fun x => z))
  (at level 20, x pattern, y at level 100, z at level 200, only parsing) : xres_scope.
#[local] Open Scope xres_scope.

(** ** Raw bytes *)

(** A byte of the memory. These are the raw bytes of the model
    [simple_pred] ([runtime_val']): an indeterminate byte, an integer, and
    the byte [i] of the pointer [p]. [XBpad] is a byte of a live block in
    which the memory has no scalar object, for example a padding byte. The
    memory does not keep the value of such a byte. The program can copy it;
    another use gives [XUnsup]. *)
Variant xbyte : Set :=
| XBundef
| XBpad
| XBval (n : N)
| XBptr (p : ptr) (i : N)
| XBmptr (cls : globname) (m : atomic_name) (i : N).
  (* ^^ the byte [i] of the pointer to member <<&cls::m>> *)
#[global] Instance xbyte_eq_dec : EqDecision xbyte.
Proof. solve_decision. Defined.

(** BRiCk does not define the type [raw_byte] of the raw bytes. The runner
    is a function of the two conversions. The extraction uses [xbyte] as the
    type [raw_byte], and the identity for both conversions. *)
Class RawBytes : Set :=
{ raw_of : xbyte -> raw_byte
; raw_to : raw_byte -> xbyte }.

Section prim.
  Context (σ : genv) `{RB : RawBytes}.

  (** The value [w] of type [ty] as the operand of an operator or of a
      conversion that gives a new value. The initialization and the assignment of an object
      of type <<unsigned char>> do not use this function: they copy an
      indeterminate byte ([basic.indet]/2). *)
  Definition x_operand (ty : type) (w : val) : xres val :=
    match w with
    | Vraw r =>
        if negb (bool_decide (drop_qualifiers ty = Tbyte)) then
          XUnsup "a raw byte at a type that is not unsigned char"
        else
        match raw_to r with
        | XBundef => XUb "the use of an indeterminate value ([basic.indet]/2)"
        | XBval n => XOk (Vint (Z.of_N n))
        | XBpad => XUnsup "an operation on a padding byte"
        | XBptr _ _ => XUnsup "an operation on a byte of a pointer"
        (* The byte of the offset of the member, in the Itanium C++ ABI. *)
        | XBmptr cls m i =>
            match fn_quals m , offset_of σ cls m with
            | None , Some z => XOk (Vint (Z.land (Z.shiftr z (8 * Z.of_N i)) 255))
            | _ , _ => XUnsup "an operation on a byte of a pointer to member function"
            end
        end
    | _ => XOk w
    end.

  #[local] Notation info := (genv_abi σ).

  (** ** Typing of values *)

  (** [x_has_type tu v ty]: the scalar value [v] has the type [ty]
      ([has_type_prop]). The function is [false] for a raw byte and for the
      types that are not scalar types. *)
  Definition x_has_type (tu : translation_unit) (v : val) (ty : type) : bool :=
    match representation_type tu ty , v with
    | Tnum sz sgn , Vint z => bool_decide (bitsize.bound (int_rank.bitsize info sz) sgn z)
    | Tbool , Vint z => bool_decide (z = 0) || bool_decide (z = 1)
    | Tchar_ ct , Vchar n => bool_decide (n < 2 ^ char_type.bitsN ct)%N
    | Tfloat_ f , Vfloat f' _ => bool_decide (f = f')
    | (Tptr _ | Tnullptr | Tref _ | Trv_ref _) , Vptr _ => true
    | Tmember_pointer _ _ , Vmember_ptr _ _ => true
    | _ , _ => false
    end.

  (** ** Truth values *)

  (** [m_truth]: the conversion of an operand to [bool]. *)
  Definition x_truth (ty : type) (w : val) : xres bool :=
    w ← x_operand ty w;;;
    xsome "the truth value of an indeterminate value" (is_true w).

  (** [m_int2bool]. *)
  Definition x_int2bool (ty : type) (w : val) : xres bool :=
    w ← x_operand ty w;;;
    xsome "the conversion to bool of a value that is not an integer" (int2bool w).

  (** ** Unary operators ([m_unop], [eval_unop]) *)

  Definition x_unop (tu : translation_unit) (o : UnOp) (t1 t : type) (w : val) : xres val :=
    match o , drop_qualifiers t1 , w with
    | Unot , Tbool , Vint a =>
        if bool_decide (a = 0) || bool_decide (a = 1)
        then XOk (Vbool (bool_decide (a = 0)))
        else XUnsup "logical negation of an ill-typed value"
    | Unot , Tfloat_ _ , Vfloat ft a => XOk (Vbool (negb (float_value.is_true a)))
    | Ubnot , Tnum sz sgn , Vint a =>
        if x_has_type tu w t1 then
          XOk (Vint (match sgn with
                     | Signed => -1 - a
                     | Unsigned => bitFlipZU (int_rank.bitsN info sz) a
                     end))
        else XUnsup "bitwise negation of an ill-typed value"
    | Uplus , Tfloat_ _ , Vfloat ft a => XOk w
    | Uplus , _ , Vint a =>
        match arith_as t1 with
        | Some _ => if x_has_type tu w t1 then XOk w else XUnsup "unary plus of an ill-typed value"
        | None => XUnsup "unary plus at this type"
        end
    | Uminus , Tfloat_ _ , Vfloat ft a => XOk (Vfloat ft (float_value.opp a))
    | Uminus , _ , Vint a =>
        if x_has_type tu w t1 then
          match arith_as t1 with
          | Some (_, Signed) =>
              if x_has_type tu (Vint (0 - a)) t1 then XOk (Vint (0 - a))
              else XUb "signed integer overflow in a negation ([expr.pre]/4)"
          | Some (sz, Unsigned) => XOk (Vint (trim (int_rank.bitsN info sz) (0 - a)))
          | None => XUnsup "unary minus at this type"
          end
        else XUnsup "unary minus of an ill-typed value"
    | _ , _ , _ => XUnsup "this unary operator at these operands"
    end.

  (** ** Binary operators without pointers ([eval_binop_pure]) *)

  Definition x_int_arith_op (bo : BinOp) : option (Z -> Z -> Z) :=
    match bo with
    | Badd => Some Z.add
    | Bsub => Some Z.sub
    | Bmul => Some Z.mul
    | _ => None
    end.

  Definition x_int_bitwise_op (bo : BinOp) : option (Z -> Z -> Z) :=
    match bo with
    | Bor => Some Z.lor
    | Band => Some Z.land
    | Bxor => Some Z.lxor
    | _ => None
    end.

  Definition x_int_rel_op (bo : BinOp) : option (Z -> Z -> bool) :=
    match bo with
    | Beq => Some Z.eqb
    | Bneq => Some (fun a b => negb (Z.eqb a b))
    | Blt => Some Z.ltb
    | Bgt => Some Z.gtb
    | Ble => Some Z.leb
    | Bge => Some Z.geb
    | _ => None
    end.

  Definition x_float_arith_op (bo : BinOp) :
      option (forall f, float_type.car f -> float_type.car f -> float_type.car f) :=
    match bo with
    | Badd => Some (@float_value.add)
    | Bsub => Some (@float_value.sub)
    | Bmul => Some (@float_value.mul)
    | Bdiv => Some (@float_value.div)
    | _ => None
    end.

  Definition x_float_rel_op (bo : BinOp) :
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

  (** The types of the operands of the relational operators ([rel_ok]). *)
  Definition x_rel_ok (ty : type) : bool :=
    match arith_as ty with
    | Some _ => true
    | None => match drop_qualifiers ty with
              | Tenum _ => true
              | _ => false
              end
    end.

  (** The operation on two floating-point values of one format. *)
  Definition x_float2 {A} (f1 : float_type.t) (a : float_type.car f1)
      (f2 : float_type.t) (b : float_type.car f2)
      (k : forall f, float_type.car f -> float_type.car f -> A) : option A :=
    match decide (f2 = f1) with
    | left E => Some (k f1 a (eq_rect f2 float_type.car b f1 E))
    | right _ => None
    end.

  Definition x_binop_int (tu : translation_unit) (bo : BinOp) (t1 t2 t : type)
      (a b : Z) : xres val :=
    let typed1 := x_has_type tu (Vint a) t1 in
    let typed2 := x_has_type tu (Vint b) t2 in
    if negb (typed1 && typed2) then XUnsup "a binary operator on an ill-typed value" else
    match bo with
    | Badd | Bsub | Bmul =>
        match x_int_arith_op bo , arith_as t1 with
        | Some o , Some (_, Signed) =>
            if x_has_type tu (Vint (o a b)) t1 then XOk (Vint (o a b))
            else XUb "signed integer overflow ([expr.pre]/4)"
        | Some o , Some (sz, Unsigned) => XOk (Vint (trim (int_rank.bitsN info sz) (o a b)))
        | _ , _ => XUnsup "integer arithmetic at this type"
        end
    | Bdiv =>
        match arith_as t1 with
        | Some _ =>
            if bool_decide (b = 0) then XUb "division by zero ([expr.mul]/4)"
            else if x_has_type tu (Vint (Z.quot a b)) t1 then XOk (Vint (Z.quot a b))
            else XUb "a quotient that the type cannot represent ([expr.mul]/4)"
        | None => XUnsup "integer division at this type"
        end
    | Bmod =>
        match arith_as t1 with
        | Some _ =>
            if bool_decide (b = 0) then XUb "remainder by zero ([expr.mul]/4)"
            else if x_has_type tu (Vint (Z.quot a b)) t1 then XOk (Vint (Z.rem a b))
            else XUb "a remainder whose quotient the type cannot represent ([expr.mul]/4)"
        | None => XUnsup "integer remainder at this type"
        end
    | Bor | Band | Bxor =>
        match x_int_bitwise_op bo , arith_as t1 with
        | Some o , Some _ => XOk (Vint (o a b))
        | _ , _ => XUnsup "a bitwise operator at this type"
        end
    | Bshl =>
        match arith_as t1 , arith_as t2 with
        | Some (w, sgn) , Some _ =>
            if negb (bool_decide (0 <= b < int_rank.bitsN info w)) then
              XUb "a shift count that is negative or not less than the width ([expr.shift]/1)"
            else if lang_version.le lang_version.Cpp20 (language_version tu) then
              XOk (Vint (match sgn with
                         | Signed => to_signed (int_rank.bitsize info w) (Z.shiftl a b)
                         | Unsigned => trim (int_rank.bitsN info w) (Z.shiftl a b)
                         end))
            else
              match sgn with
              | Signed =>
                  if bool_decide (0 <= a) &&
                     x_has_type tu (Vint (Z.shiftl a b)) (Tnum w Unsigned)
                  then XOk (Vint (to_signed (int_rank.bitsize info w) (Z.shiftl a b)))
                  else XUb "a left shift of a signed value that is undefined before C++20"
              | Unsigned => XOk (Vint (trim (int_rank.bitsN info w) (Z.shiftl a b)))
              end
        | _ , _ => XUnsup "a shift at this type"
        end
    | Bshr =>
        match arith_as t1 , arith_as t2 with
        | Some (w, sgn) , Some _ =>
            if negb (bool_decide (0 <= b < int_rank.bitsN info w)) then
              XUb "a shift count that is negative or not less than the width ([expr.shift]/1)"
            else if lang_version.le lang_version.Cpp20 (language_version tu) || bool_decide (0 <= a) then
              XOk (Vint (match sgn with
                         | Signed => Z.shiftr a b
                         | Unsigned => trim (int_rank.bitsN info w) (Z.shiftr a b)
                         end))
            else XUnsup "a right shift of a negative value before C++20"
        | _ , _ => XUnsup "a shift at this type"
        end
    | Beq | Bneq | Blt | Bgt | Ble | Bge =>
        match x_int_rel_op bo with
        | Some o =>
            if x_rel_ok t1 then XOk (Vbool (o a b))
            else XUnsup "a comparison at this type"
        | None => XUnsup "a comparison"
        end
    | _ => XUnsup "this binary operator on integers"
    end.

  Definition x_binop_pure (tu : translation_unit) (bo : BinOp) (t1 t2 t : type)
      (w1 w2 : val) : xres val :=
    match w1 , w2 with
    | Vint a , Vint b => x_binop_int tu bo t1 t2 t a b
    | Vfloat f1 a , Vfloat f2 b =>
        match x_float_arith_op bo , x_float_rel_op bo with
        | Some o , _ =>
            xsome "a floating-point operator on two formats"
              (x_float2 f1 a f2 b (fun f x y => Vfloat f (o f x y)))
        | None , Some o =>
            xsome "a floating-point comparison on two formats"
              (x_float2 f1 a f2 b (fun f x y => Vbool (o f x y)))
        | None , None => XUnsup "this binary operator on floating-point values"
        end
    | Vptr p1 , Vptr p2 =>
        match bo , drop_qualifiers t1 , drop_qualifiers t2 with
        | Beq , Tnullptr , Tnullptr => XOk (Vbool true)
        | Bneq , Tnullptr , Tnullptr => XOk (Vbool false)
        | _ , _ , _ => XUnsup "this binary operator on pointers"
        end
    | _ , _ => XUnsup "this binary operator at these operands"
    end.

  (** ** Conversions ([m_integral], [m_float]) *)

  (** [enum_conv_ok]. *)
  Definition x_enum_conv_ok (tu : translation_unit) (from to : type) (v : val) : bool :=
    match drop_qualifiers to with
    | Tenum nm =>
        match enum_value_range tu nm with
        | Some (lo, hi) =>
            match representation_type tu from , v with
            | (Tbool | Tnum _ _) , Vint z => bool_decide (lo <= z <= hi)
            | Tchar_ ct , Vchar n => bool_decide (lo <= char_to_Z_for_float σ ct n <= hi)
            | _ , _ => false
            end
        | None => true
        end
    | _ => true
    end.

  (** [conv_int], without its typing premise for [v]. *)
  Definition x_conv_int_raw (tu : translation_unit) (from to : type) (v : val) : xres val :=
    match representation_type tu from , representation_type tu to , v with
    | Tbool , Tnum _ _ , Vint z => XOk (Vbool (bool_decide (z <> 0)))
    | Tbool , Tchar_ _ , Vint z => XOk (Vchar (if bool_decide (z <> 0) then 1 else 0)%N)
    | Tnum _ _ , Tbool , Vint z => XOk (Vbool (bool_decide (z <> 0)))
    | Tnum _ _ , Tnum sz Unsigned , Vint z =>
        XOk (Vint (to_unsigned (int_rank.bitsize info sz) z))
    | Tnum _ _ , Tnum sz Signed , Vint z =>
        if lang_version.le lang_version.Cpp20 (language_version tu) then
          XOk (Vint (to_signed (int_rank.bitsize info sz) z))
        else if x_has_type tu v (Tnum sz Signed) then XOk v
        else XUnsup "a conversion to a signed type whose result is implementation-defined before C++20"
    | Tbool , Tbool , _ => XOk v
    | Tchar_ _ , Tbool , Vchar n => XOk (Vbool (bool_decide (n <> 0%N)))
    | Tnum sz sgn , Tchar_ ct , Vint z =>
        XOk (Vchar (to_char (int_rank.bitsN info sz) sgn (char_type.bitsN ct) z))
    | Tchar_ ct , Tnum sz sgn , Vchar n =>
        XOk (Vint (of_char (char_type.bitsN ct) (signedness_of_char σ ct)
                     (int_rank.bitsN info sz) sgn n))
    | Tchar_ ct , Tchar_ ct' , Vchar n =>
        XOk (Vchar (char_to_char (char_type.bitsN ct) (signedness_of_char σ ct)
                      (char_type.bitsN ct') n))
    | _ , _ , _ => XUnsup "this integral conversion"
    end.

  Definition x_integral (tu : translation_unit) (from to : type) (w : val) : xres val :=
    w ← (match x_operand from w with
         | XUb w =>
             if bool_decide (drop_qualifiers to = Tenum (Nscoped (Nglobal (Nid "std")) (Nid "byte")))
             then XUnsup "the conversion of an indeterminate value to std::byte ([basic.indet]/2)"
             else XUb w
         | x => x
         end);;;
    if negb (x_has_type tu w from) then XUnsup "an integral conversion of an ill-typed value"
    else if negb (x_enum_conv_ok tu from to w) then
      XUb "a conversion to an enumeration of a value out of its range ([expr.static.cast]/8)"
    else x_conv_int_raw tu from to w.

  (** [conv_float], then [enum_conv_ok] for the result. *)
  Definition x_float (tu : translation_unit) (from to : type) (w : val) : xres val :=
    w ← x_operand from w;;;
    if negb (x_has_type tu w from) then XUnsup "a floating-point conversion of an ill-typed value" else
    r ← match representation_type tu from , representation_type tu to , w with
        | Tbool , Tfloat_ f , Vint z =>
            XOk (Vfloat f (float_value.of_int f (if bool_decide (z <> 0) then 1 else 0)))
        | Tnum _ _ , Tfloat_ f , Vint z => XOk (Vfloat f (float_value.of_int f z))
        | Tchar_ ct , Tfloat_ f , Vchar n =>
            XOk (Vfloat f (float_value.of_int f (char_to_Z_for_float σ ct n)))
        | Tfloat_ _ , Tbool , Vfloat f z => XOk (Vbool (float_value.is_true z))
        | Tfloat_ _ , Tnum _ _ , Vfloat f z =>
            match float_value.to_int z with
            | Some n =>
                if x_has_type tu (Vint n) to then XOk (Vint n)
                else XUb "a floating-point value that the integer type cannot represent ([conv.fpint]/1)"
            | None => XUb "a floating-point value without an integer value ([conv.fpint]/1)"
            end
        | Tfloat_ _ , Tchar_ ct , Vfloat f z =>
            xdef "a floating-point value that the character type cannot represent ([conv.fpint]/1)"
              (Vchar <$> float_to_char σ f ct z)
        | Tfloat_ _ , Tfloat_ f , Vfloat f' z =>
            xdef "a floating-point value out of the range of the target format ([conv.double]/1)"
              (Vfloat f <$> float_value.cast f' f z)
        | _ , _ , _ => XUnsup "this floating-point conversion"
        end;;;
    if x_enum_conv_ok tu to to r then XOk r
    else XUb "a conversion to an enumeration of a value out of its range ([expr.static.cast]/8)".

  (** [m_convert]: the integral conversion or the floating-point conversion. *)
  Definition x_convert (tu : translation_unit) (from to : type) (w : val) : xres val :=
    match representation_type tu from , representation_type tu to with
    | Tfloat_ _ , _ | _ , Tfloat_ _ => x_float tu from to w
    | _ , _ => x_integral tu from to w
    end.

  (** ** Builtin functions ([m_builtin]) *)

  Definition x_builtin (op : builtin_op) (vs : list val) : xres val :=
    match op , vs with
    | BOfirst , w :: _ => XOk w
    | BOffs sz , [Vint n] => XOk (Vint (first_set (int_rank.bitsize info sz) n))
    | BOctz sz , [Vint n] =>
        if bool_decide (n = 0) then XUb "__builtin_ctz of 0"
        else XOk (Vint (trailing_zeros (int_rank.bitsize info sz) n))
    | BOclz sz , [Vint n] =>
        if bool_decide (n = 0) then XUb "__builtin_clz of 0"
        else XOk (Vint (leading_zeros (int_rank.bitsize info sz) n))
    | BObswap w , [Vint n] => XOk (Vint (bswap w n))
    | BOunreachable , _ => XUb "a call of __builtin_unreachable"
    | BOsecond , _ :: w :: _ => XOk w
    | BOconst z , _ => XOk (Vint z)
    | _ , _ => XUnsup "a builtin function at these arguments"
    end.
End prim.
