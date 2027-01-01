(*
 * Copyright (c) 2024 BlueRock Security, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)

Require Import skylabs.lang.cpp.syntax.types(drop_qualifiers).
Require Import skylabs.lang.cpp.parser.prelude.
Require Import skylabs.lang.cpp.parser.lang.

#[local] Arguments force_some _ {_} : assert.	(** TODO: Upstream? *)

(** * Derived expressions emitted by cpp2v *)

Module ParserExpr.
  (**
  Smart constructors keep cpp2v from depending on which source spellings are
  core constructors and which are syntactic sugar.
  *)

  Definition Ecstyle_cast (c : Cast) (t : type) (e : Expr) : Expr :=
    Eexplicit_cast cast_style.c t (Ecast c e).
  Definition Efunctional_cast (c : Cast) (t : type) (e : Expr) : Expr :=
    Eexplicit_cast cast_style.functional t (Ecast c e).

  Definition fuse_dependent_cast (s : cast_style.t) (c : Cast) (t : type) (e : Expr) : Expr :=
    Eexplicit_cast s t (Ecast c e).
(*
    match c with
    | Cdependent t' =>
        if bool_decide (t = t') then
          Eexplicit_cast s t e
        else
          Eexplicit_cast s t (Ecast c e)
    (* TODO: use [Eunsupported] *)
    | _ =>
        Eexplicit_cast s t (Ecast c e)
    end.
*)

  (* Keeping [Eexplicit_cast] as an annotation (with a no-op semantics) makes it easy
     to give it semantics.
     Alternatively, we could fuse these symbols, but then we would need to give
     separate rules for each type of cast at each WP.
   *)
  Definition Edynamic_cast (c : Cast) (t : type) (e : Expr) : Expr :=
    Eexplicit_cast cast_style.dynamic t (Ecast c e).

    (*
    match c with
    | Cdynamic t' =>
        if bool_decide (t = t') then
          Eexplicit_cast cast_style.dynamic t e
        else
          Eexplicit_cast cast_style.dynamic t (Ecast c e)
    | _ =>
        fuse_dependent_cast cast_style.dynamic c t e
    end. *)
  Definition Estatic_cast := fuse_dependent_cast cast_style.static.
  Definition Econst_cast := fuse_dependent_cast cast_style.const.
  Definition Ereinterpret_cast := fuse_dependent_cast cast_style.reinterpret.
  Definition Ebuiltin_bit_cast := fuse_dependent_cast cast_style.functional.

  (* These are syntactic markers to avoid parse errors when features are not
     supported.

     See <https://gcc.gnu.org/onlinedocs/gcc/Alternate-Keywords.html>
   *)
  Definition Eextension (e : Expr) : Expr := e.

  (** GNU <<__null>>, the <<NULL>> of GNU C++'s <<stddef.h>>: "a null pointer
      constant that has integral type (e.g., int or long) and is the same size
      and alignment as a pointer"
      (<https://clang.llvm.org/doxygen/classclang_1_1GNUNullExpr.html#details>);
      g++ agrees.  We model it as the integer literal 0 of that type [t], which
      is a null pointer constant (<https://eel.is/c++draft/conv.ptr#1>) and a
      valid <<NULL>>, like <<0L>>
      (<https://eel.is/c++draft/support.types.nullptr#2>).  Where a pointer is
      expected, clang wraps it in [Cnull2ptr], which yields [nullptr].

      NOTE: this used to be [Ecast (Cptr2int t) Enull], which has no semantics:
      [wp_operand_ptr2int] requires an operand of pointer type, not
      [Tnullptr]. *)
  Definition Egnu_null (t : type) : Expr :=
    Eint 0 t.

  Definition Enoexcept (_ : Expr) (val : bool) : Expr :=
    Ebool val.

  Definition Efloat_of_bits (ft : float_type.t) (bits : Z) : Expr :=
    Efloat ft (float_value.of_bits ft bits).

  Definition Ealignof_preferred (e : type + Expr) (t : type) :=
    Eunsupported "alignof_preferred" t.

  (**
  We use [Esizeof_pack None] before template instantiation, and [Esizeof_pack (Some n)] after.
  *)
  Definition Esizeof_pack (on : option N) (pack : ident) (sizeof_ty : type) :=
    match on with
    | Some n => Eint (Z.of_N n) sizeof_ty
    | None => Eunresolved_sizeof_pack pack sizeof_ty
    end.

  Definition Eoperator_member_call (oo : OverloadableOperator) (nm : obj_name) (ct : dispatch_type) (ft : type) (es : list Expr) : Expr :=
    Eoperator_call oo (operator_impl.MFunc nm ct ft) es.

  Definition Eoperator_call (oo : OverloadableOperator) (nm : obj_name) (ft : type) (es : list Expr) : Expr :=
    Eoperator_call oo (operator_impl.Func nm ft) es.

  Definition Static_dispatch : dispatch_type := Static.

  Definition Eenum_const_at (gn : name) (c : ident) (ty : exprtype) : Expr :=
    Ecast (Cintegral ty) (Eenum_const gn c).

  Definition Ebuiltin (nm : obj_name) (ty : type) : Expr :=
    Ecast (Cbuiltin2fun $ Tptr ty) (Eglobal nm ty).

  (* [Esource_loc name e] represents a call to the source location builtin <<name>>.
     The result of this function call is the value returned by the expression <<e>>.
   *)
  Definition Esource_loc (name : bs) (e : Expr) : Expr := e.

  Variant member_type : Set :=
    | Field (_ : atomic_name) (_ : bool) (_ : type)
    | Enum (_ : name)
    | Static (_ : name) (_ : type).

  Definition Emember (arrow : bool) (e_orig : Expr) (f : member_type) : force_some Expr :=
    option.get_some $
      match f with
      | Field f mut ty => Some $ Emember arrow e_orig f mut ty
      | Enum (Nscoped en (Nid arg)) =>
          Some $ Emember_ignore arrow e_orig (Eenum_const en arg)
      | Static on ty =>
          Some $ Emember_ignore arrow e_orig (Eglobal on ty)
      | _ => None
      end.

  (** A default member initializer in the member initializer list of a
      constructor. In an initializer list, it is [Edefault_init]. *)
  Definition Edefault_init_expr (e : Expr) : Expr := e.

  Definition Eunevaluated_var (var : ident) (t : type): Expr :=
    Eunsupported ("Unevaluated variable: " ++ var) (Tref t).

  Definition Ecapture (qual : type_qualifiers) (fld : field_name.t) (lambda : name) (capture_field_type : type) : Expr :=
    Emember true (Ethis (Tptr $ tqualified qual (Tnamed lambda))) (Field fld false capture_field_type).

  Notation Ecapture_var qual lambda_class name capture_field_type :=
    (Ecapture qual (field_name.CaptureVar name) lambda_class capture_field_type) (only parsing).

  (* NOTE: [Ecapture] always produces a GLvalue and <<this>> is a PR value.
     The field will store a pointer, so we must read the pointer with [Ecast Cl2r] *)
  Notation Ecapture_this qual lambda_class capture_field_type :=
    (Ecast Cl2r (Ecapture qual field_name.CaptureThis lambda_class capture_field_type)) (only parsing).

  Definition Econcept_specialization (nm : name) (val : option bool) : Expr :=
    match val with
    | None => Eunsupported "unresolved concept specialization" Tbool
    | Some val => Ebool val
    end.

End ParserExpr.
