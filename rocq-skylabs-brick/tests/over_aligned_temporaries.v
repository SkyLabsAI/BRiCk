(*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)
Require Import skylabs.prelude.base.
Require Import skylabs.lang.cpp.syntax.
Require Import skylabs.lang.cpp.syntax.supported.
Require Import skylabs.lang.cpp.semantics.
Require Import skylabs.lang.cpp.logic.
Require Import skylabs.lang.cpp.parser.
Require Import skylabs.lang.cpp.parser.plugin.cpp2v.

(** * Temporaries of typedefs that raise the alignment

A reference to such a typedef gives a proof the alignment of the typedef, with
no obligation ([wp_initialize], [has_type_ref']). The temporary that it refers
to can have less: the compilers do not always use the type of the typedef, and
they do not agree. So a temporary only has the natural alignment, and cpp2v
prints a no-op cast of the temporary to the type of the reference, which asks
for a proof of the alignment ([checked]). *)

#[check_types]
cpp.prog source flags "-std=c++20 --target=x86_64-linux-gnu -w" prog cpp:{{
typedef int I64 __attribute__((aligned(64)));
struct alignas(32) S { char x; S(char); S(const S &); ~S(); };
typedef S O __attribute__((aligned(64)));
typedef int A64[2] __attribute__((aligned(64)));
typedef int I1 __attribute__((aligned(1)));
typedef I64 *P64 __attribute__((aligned(64)));
typedef I64 *P32 __attribute__((aligned(32)));
typedef int Row[16] __attribute__((aligned(64)));
typedef Row Rows[1] __attribute__((aligned(4)));
typedef Rows Cube[1];
struct __attribute__((packed)) Packed { char c; I64 x; };
using rref = int &&;
using rref64 = I64 &&;
using cref = const int &;

I64 make_int();
int make_plain();
O make();
S make_natural();
I1 make_low();
P32 make_ptr();
void lowI64(const I64 &);
void lowI64r(I64 &&);
void lowTransformed(const __remove_const(const I64) &);
void lowI(const int &);
void lowIr(int &&);
void lowO(const O &);
void lowS(const S &);
void lowA(const A64 &);
void lowP(P32 const &);
void lowPointer(const I64 *);
void low_default(const int & = make_int());
void lowRows(int (&&)[1][16]);
void lowCube(int (&&)[1][1][16]);
void low_later(const I1 &);

void scalar_brace() { lowI64(I64{5}); }
void scalar_call() { lowI64(make_int()); }
void scalar_cond(bool b) { lowI64(b ? I64{1} : I64{2}); }
void scalar_pointer() { lowP(static_cast<P64>(make_ptr())); }
void object_ctor() { lowO(O('a')); }
void object_copy(S &s) { lowO(O(s)); }
void object_call() { lowO(make()); }
void object_member() { make().x; }
void array_brace() { lowA(A64{1, 2}); }

void scalar_literal() { lowI64(5); }
void scalar_transformed() { lowTransformed(5); }
void scalar_cast() { lowI64(I64(5)); }
void scalar_cast_call() { lowI64((I64)make_plain()); }
void scalar_comma() { lowI64((0, 5)); }
void scalar_xvalue() { lowI64r(I64(5)); }
void object_cast() { lowO(static_cast<O>(S('a'))); }
void object_cast_call() { lowO(O(make_natural())); }
void object_natural() { lowO(S('a')); }
void object_mixed(bool b) { lowO(b ? O('a') : S('b')); }
void object_mixed_swapped(bool b) { lowO(b ? S('a') : O('b')); }
void object_cast_member() { static_cast<O>(S('a')).x; }

void scalar_natural_ref() { lowI(I64(5)); }
void scalar_call_natural_ref() { lowI(make_int()); }
void scalar_default_natural_ref() { low_default(); }
void scalar_ref_cast() { lowI64(static_cast<const int &>(make_int())); }
void scalar_ref_cast_natural() { lowI(static_cast<const int &>(make_int())); }
void scalar_init_natural_ref() { lowIr(I64()); }
void scalar_comma_natural_ref() { lowIr((0, I64())); }
void scalar_ref_brace() { lowI64r(rref{make_int()}); }
void scalar_ref64_brace() { lowIr(rref64{5}); }
void address_ref_brace() { lowPointer(&cref{make_int()}); }
void scalar_comma_ref_brace() { lowI64r((0, rref{make_int()})); }
void scalar_packed(Packed &p) { lowIr(p.x++); }
void object_ref_cast() { lowO(static_cast<const S &>(make())); }
void object_natural_ref() { lowS(static_cast<O>(S('a'))); }
void object_ctor_natural_ref() { lowS(O('a')); }

void low_cast() { lowI((int)make_low()); }
void low_ref() { lowI(static_cast<const I1 &>(5)); }
void low_ref_redeclared() { low_later(5); }
void low_later(const int &) {}
void raised_elements() { lowRows(Rows{}); }
void raised_inner_elements() { lowCube(Cube{}); }
}}.

(** Explicit object parameters and static operators need C++23. *)
#[check_types]
cpp.prog operators flags "-std=c++23 --target=x86_64-linux-gnu -w" prog cpp:{{
typedef int I64 __attribute__((aligned(64)));
struct Explicit { void operator()(this Explicit, const I64 &); };
struct Implicit { void operator()(const I64 &); };
struct Static { static void operator()(int, const I64 &); };
void explicit_object() { Explicit{}(5); }
void implicit_object() { Implicit{}(5); }
void static_operator() { Static{}(1, 5); }
}}.

(** The type checker does not accept the output for these functions. cpp2v prints
    the [const] of [const L] at the array for the argument, and at its elements
    for the parameter. The checker does not accept [a ?: b] for this type. *)
cpp.prog unchecked flags "-std=c++23 --target=x86_64-linux-gnu -w" prog cpp:{{
typedef int I64 __attribute__((aligned(64)));
typedef int I1 __attribute__((aligned(1)));
typedef I1 L[2];
typedef int N[2];
void lowN(const N &);
void low_elements() { lowN(L{1, 2}); }

using rref = int &&;
I64 make_int();
void lowI64r(I64 &&);
void gnu_conditional() { lowI64r(rref{make_int()} ?: rref{make_int()}); }
}}.

(** The expression of a function, without the mark for the end of the
    full-expression. *)
Definition expr_in (tu : translation_unit) (n : name) : option Expr :=
  if tu.(symbols) !! n is Some (Ofunction f) then
    if f.(f_body) is Some (Impl (Sseq [Sexpr (Eandclean e)])) then Some e
    else if f.(f_body) is Some (Impl (Sseq [Sexpr e])) then Some e else None
  else None.

Definition expr : name -> option Expr := expr_in source.

(** The argument of the call in a function. *)
Definition arg_in (tu : translation_unit) (n : name) : option Expr :=
  if expr_in tu n is Some (Ecall _ [e]) then Some e else None.
Definition arg : name -> option Expr := arg_in source.

Abbreviation S := (Tnamed (Nglobal (Nid "S"%pstring))).

(** [temp t e]: the temporary that [e] initializes has the alignment of [t]. *)
Definition temp (t : type) (e : Expr) : Expr :=
  Ematerialize_temp (Ecast (Cnoop (Tconst t)) e) Lvalue.
(** [checked t e]: the reference to this temporary needs 64 bytes. *)
Definition checked (t : type) (e : Expr) : Expr :=
  Ecast (Cnoop (Tref (Tconst (Trealigned 64 t)))) (temp t e).

Definition ctor (c : N) : Expr :=
  Eexplicit_cast cast_style.functional S (Ecast (Cctor S)
    (Econstructor "S::S(char)"%cpp_name [Echar c Tchar] S)).
Definition call (n : name) (t : type) : Expr :=
  Ecall (Ecast Cfun2ptr (Eglobal n (Tfunction type CC_C Ar_Definite t []))) [].
Definition cast (s : cast_style.t) (t : type) (e : Expr) : Expr :=
  Eexplicit_cast s t (Ecast (Cnoop t) e).
Definition b : Expr := Ecast Cl2r (Evar "b"%pstring Tbool).

(** ** Both compilers use the alignment of the typedef *)

Goal arg "scalar_brace()"%cpp_name =
  Some (checked Tint (cast cast_style.functional Tint (Eint 5 Tint))).
Proof. vm_compute. reflexivity. Qed.

Goal arg "scalar_call()"%cpp_name = Some (checked Tint (call "make_int()"%cpp_name Tint)).
Proof. vm_compute. reflexivity. Qed.

Goal arg "scalar_cond(bool)"%cpp_name =
  Some (checked Tint
    (Eif b (cast cast_style.functional Tint (Eint 1 Tint))
           (cast cast_style.functional Tint (Eint 2 Tint)) Tint)).
Proof. vm_compute. reflexivity. Qed.

(** The pointee keeps its alignment. *)
Goal arg "scalar_pointer()"%cpp_name =
  Some (let t := Tptr (Trealigned 64 Tint) in
    Ecast (Cnoop (Tref (Tconst (Trealigned 32 t))))
      (temp t (cast cast_style.static t (call "make_ptr()"%cpp_name t)))).
Proof. vm_compute. reflexivity. Qed.

Goal arg "object_ctor()"%cpp_name = Some (checked S (ctor 97)).
Proof. vm_compute. reflexivity. Qed.

Goal arg "object_call()"%cpp_name = Some (checked S (call "make()"%cpp_name S)).
Proof. vm_compute. reflexivity. Qed.

Goal expr "object_member()"%cpp_name =
  Some (Emember false
    (Ecast (Cnoop (Trv_ref (Trealigned 64 S)))
       (Ematerialize_temp (call "make()"%cpp_name S) Xvalue))
    (Field (field_name.Id "x"%pstring) false Tchar)).
Proof. vm_compute. reflexivity. Qed.

(** The qualifiers of an array type are those of its elements. *)
Goal arg "array_brace()"%cpp_name =
  Some (let t := Tarray Tint 2 in
    Ecast (Cnoop (Tref (Trealigned 64 (Tarray (Tconst Tint) 2))))
      (temp t (cast cast_style.functional t (Einitlist [Eint 1 Tint; Eint 2 Tint] None t)))).
Proof. vm_compute. reflexivity. Qed.

(** ** A compiler uses less

For a scalar, Clang uses the type of the operand under the no-op casts, and GCC
the type of the reference. For a class, both can use the type of an operand. *)

Goal arg "object_copy(S&)"%cpp_name =
  Some (checked S (Eexplicit_cast cast_style.functional S (Ecast (Cctor S)
    (Econstructor "S::S(const S&)"%cpp_name
       [Ecast (Cnoop (Tref (Tconst S))) (Evar "s"%pstring (Tref S))] S)))).
Proof. vm_compute. reflexivity. Qed.

Goal arg "scalar_literal()"%cpp_name = Some (checked Tint (Eint 5 Tint)).
Proof. vm_compute. reflexivity. Qed.
(** The typedef can be under a type transformation. *)
Goal arg "scalar_transformed()"%cpp_name = arg "scalar_literal()"%cpp_name.
Proof. vm_compute. reflexivity. Qed.

Goal arg "scalar_cast()"%cpp_name =
  Some (checked Tint (cast cast_style.functional Tint (Eint 5 Tint))).
Proof. vm_compute. reflexivity. Qed.

Goal arg "scalar_cast_call()"%cpp_name =
  Some (checked Tint (cast cast_style.c Tint (call "make_plain()"%cpp_name Tint))).
Proof. vm_compute. reflexivity. Qed.

Goal arg "scalar_comma()"%cpp_name =
  Some (checked Tint (Ecomma (Eint 0 Tint) (Eint 5 Tint))).
Proof. vm_compute. reflexivity. Qed.

Goal arg "scalar_xvalue()"%cpp_name =
  Some (Ecast (Cnoop (Trv_ref (Trealigned 64 Tint)))
    (Ematerialize_temp (cast cast_style.functional Tint (Eint 5 Tint)) Xvalue)).
Proof. vm_compute. reflexivity. Qed.

Goal arg "object_cast()"%cpp_name = Some (checked S (cast cast_style.static S (ctor 97))).
Proof. vm_compute. reflexivity. Qed.

Goal arg "object_cast_call()"%cpp_name =
  Some (checked S (cast cast_style.functional S (call "make_natural()"%cpp_name S))).
Proof. vm_compute. reflexivity. Qed.

Goal arg "object_natural()"%cpp_name = Some (checked S (ctor 97)).
Proof. vm_compute. reflexivity. Qed.

(** Clang can use the type of one arm, and GCC that of the other. *)
Goal arg "object_mixed(bool)"%cpp_name = Some (checked S (Eif b (ctor 97) (ctor 98) S)).
Proof. vm_compute. reflexivity. Qed.
Goal arg "object_mixed_swapped(bool)"%cpp_name = arg "object_mixed(bool)"%cpp_name.
Proof. vm_compute. reflexivity. Qed.

Goal expr "object_cast_member()"%cpp_name =
  Some (Emember false
    (Ecast (Cnoop (Trv_ref (Trealigned 64 S)))
       (Ematerialize_temp (cast cast_style.static S (ctor 97)) Xvalue))
    (Field (field_name.Id "x"%pstring) false Tchar)).
Proof. vm_compute. reflexivity. Qed.

(** ** References to the natural type

The conversion of the reference checks the natural alignment, which is the only
one that a proof can then use. *)

Goal arg "scalar_natural_ref()"%cpp_name =
  Some (Ecast (Cnoop (Tref (Tconst Tint)))
    (temp Tint (cast cast_style.functional Tint (Eint 5 Tint)))).
Proof. vm_compute. reflexivity. Qed.

Definition natural_temp : Expr := temp Tint (call "make_int()"%cpp_name Tint).
Goal arg "scalar_call_natural_ref()"%cpp_name =
  Some (Ecast (Cnoop (Tref (Tconst Tint))) natural_temp).
Proof. vm_compute. reflexivity. Qed.
Goal arg "scalar_default_natural_ref()"%cpp_name =
  Some (Ecast (Cnoop (Tref (Tconst Tint))) (Eimplicit natural_temp)).
Proof. vm_compute. reflexivity. Qed.

(** The operand has no alignment also without a cast to its type. *)
Goal arg "scalar_init_natural_ref()"%cpp_name =
  Some (Ecast (Cnoop (Trv_ref Tint)) (Ematerialize_temp (Eimplicit_init Tint) Xvalue)).
Proof. vm_compute. reflexivity. Qed.
Goal arg "scalar_comma_natural_ref()"%cpp_name =
  Some (Ecast (Cnoop (Trv_ref Tint))
    (Ematerialize_temp (Ecomma (Eint 0 Tint) (Eimplicit_init Tint)) Xvalue)).
Proof. vm_compute. reflexivity. Qed.

(** The arguments of an overloaded operator start with the object. Only an
    explicit object is a parameter too. *)
Definition last_arg (n : name) : option Expr :=
  if expr_in operators n is Some (core.Eoperator_call _ _ es) then last es else None.
Goal map last_arg ["explicit_object()"; "implicit_object()"; "static_operator()"]%cpp_name =
  replicate 3 (Some (checked Tint (Eint 5 Tint))).
Proof. vm_compute. reflexivity. Qed.

(** The common operand of [a ?: b] and the second arm have a check. *)
Goal (if arg_in unchecked "gnu_conditional()"%cpp_name is
        Some (Eif2 _ (Ecast (Cnoop common) _) _ (Eopaque_ref _ th) (Ecast (Cnoop el) _) ty)
      then [common; th; el; ty] else []) =
  replicate 4 (Trv_ref (Trealigned 64 Tint)).
Proof. vm_compute. reflexivity. Qed.

(** The reference of an explicit cast. A second reference that needs 64 bytes has
    its own check. *)
Definition ref_cast : Expr :=
  Eexplicit_cast cast_style.static (Tref (Tconst Tint))
    (Ecast (Cnoop (Tref (Tconst Tint))) natural_temp).
Goal arg "scalar_ref_cast()"%cpp_name =
  Some (Ecast (Cnoop (Tref (Tconst (Trealigned 64 Tint)))) ref_cast).
Proof. vm_compute. reflexivity. Qed.
Goal arg "scalar_ref_cast_natural()"%cpp_name = Some ref_cast.
Proof. vm_compute. reflexivity. Qed.

(** For a braced cast, Clang uses the type of the operand. A cast to this type is
    around the cast to the written type. *)
Goal arg "scalar_ref_brace()"%cpp_name =
  Some (Ecast (Cnoop (Trv_ref (Trealigned 64 Tint)))
    (Eexplicit_cast cast_style.functional (Trv_ref Tint) (Ecast (Cnoop (Trv_ref Tint))
       (Ematerialize_temp (call "make_int()"%cpp_name Tint) Xvalue)))).
Proof. vm_compute. reflexivity. Qed.
Goal arg "address_ref_brace()"%cpp_name =
  Some (Eaddrof
    (Ecast (Cnoop (Tref (Tconst (Trealigned 64 Tint))))
       (Eexplicit_cast cast_style.functional (Tref (Tconst Tint))
          (Ecast (Cnoop (Tref (Tconst Tint))) natural_temp)))).
Proof. vm_compute. reflexivity. Qed.
Goal arg "scalar_comma_ref_brace()"%cpp_name =
  option_map (Ecomma (Eint 0 Tint)) (arg "scalar_ref_brace()"%cpp_name).
Proof. vm_compute. reflexivity. Qed.
Goal arg "scalar_ref64_brace()"%cpp_name =
  Some (let t := Trv_ref (Trealigned 64 Tint) in
    Ecast (Cnoop (Trv_ref Tint))
      (Eexplicit_cast cast_style.functional t (Ecast (Cnoop t)
         (Ematerialize_temp (Eint 5 Tint) Xvalue)))).
Proof. vm_compute. reflexivity. Qed.

(** The value of an under-aligned field has no alignment. *)
Goal arg "scalar_packed(Packed&)"%cpp_name =
  Some (Ecast (Cnoop (Trv_ref Tint)) (Ematerialize_temp
    (Epostinc (Emember false (Evar "p"%pstring (Tref (Tnamed (Nglobal (Nid "Packed"%pstring)))))
       (Field (field_name.Id "x"%pstring) false (Trealigned 1 Tint))) Tint) Xvalue)).
Proof. vm_compute. reflexivity. Qed.

Goal arg "object_ref_cast()"%cpp_name =
  Some (Ecast (Cnoop (Tref (Tconst (Trealigned 64 S))))
    (Eexplicit_cast cast_style.static (Tref (Tconst S))
       (Ecast (Cnoop (Tref (Tconst S))) (temp S (call "make()"%cpp_name S))))).
Proof. vm_compute. reflexivity. Qed.

Goal arg "object_natural_ref()"%cpp_name =
  Some (Ecast (Cnoop (Tref (Tconst S))) (temp S (cast cast_style.static S (ctor 97)))).
Proof. vm_compute. reflexivity. Qed.

Goal arg "object_ctor_natural_ref()"%cpp_name =
  Some (Ecast (Cnoop (Tref (Tconst S))) (temp S (ctor 97))).
Proof. vm_compute. reflexivity. Qed.

(** ** Less than the natural alignment

Clang gives the temporary the alignment of the operand under the cast, and GCC
gives it that of the reference. *)

Goal arg "low_cast()"%cpp_name =
  Some (Eunsupported "MaterializeTemporaryExpr"%pstring (Tref (Tconst Tint))).
Proof. vm_compute. reflexivity. Qed.

Goal arg "low_ref()"%cpp_name =
  Some (Ecast (Cnoop (Tref (Tconst Tint)))
    (Eexplicit_cast cast_style.static (Tref (Tconst (Trealigned 1 Tint)))
      (Ecast (Cnoop (Tref (Tconst (Trealigned 1 Tint))))
        (Eunsupported "MaterializeTemporaryExpr"%pstring (Tref (Tconst Tint)))))).
Proof. vm_compute. reflexivity. Qed.

(** GCC uses the type in the declaration that the call sees. cpp2v refuses the
    call. *)
Goal expr "low_ref_redeclared()"%cpp_name =
  Some (Eunsupported "CallExpr"%pstring Tvoid).
Proof. vm_compute. reflexivity. Qed.

(** Clang gives the array the alignment of its elements, but assumes the natural
    one behind the reference. *)
Goal arg_in unchecked "low_elements()"%cpp_name =
  Some (Ecast (Cnoop (Tref (Tconst (Tarray Tint 2))))
    (Eunsupported "MaterializeTemporaryExpr"%pstring
      (Tref (Tconst (Tarray (Trealigned 1 Tint) 2))))).
Proof. vm_compute. reflexivity. Qed.

(** ** Elements with a raised alignment

The type of the array keeps the alignment 64 of the elements, but the compilers
use the alignment 4 of the outer typedef. *)

Goal arg "raised_elements()"%cpp_name =
  Some (Ecast (Cnoop (Trv_ref (Tarray (Tarray Tint 16) 1)))
    (Eunsupported "MaterializeTemporaryExpr"%pstring
       (Trv_ref (Trealigned 4 (Tarray (Trealigned 64 (Tarray Tint 16)) 1))))).
Proof. vm_compute. reflexivity. Qed.
Goal arg "raised_inner_elements()"%cpp_name =
  Some (Ecast (Cnoop (Trv_ref (Tarray (Tarray (Tarray Tint 16) 1) 1)))
    (Eunsupported "MaterializeTemporaryExpr"%pstring
       (Trv_ref (Tarray (Trealigned 4 (Tarray (Trealigned 64 (Tarray Tint 16)) 1)) 1)))).
Proof. vm_compute. reflexivity. Qed.
