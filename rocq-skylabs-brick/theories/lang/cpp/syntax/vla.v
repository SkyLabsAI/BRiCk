(*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)
Require Import skylabs.prelude.base.
Require Import skylabs.lang.cpp.syntax.core.
Require Import skylabs.lang.cpp.syntax.types.
Require Import skylabs.lang.cpp.syntax.typing.

(** * Variable-length arrays in operands that are not evaluated

    C++ does not evaluate the operand of <<sizeof>>, <<alignof>> or
    <<noexcept>>, and Clang agrees. Variable-length arrays are an extension of
    GCC and Clang. In C++, GCC evaluates the bound of a variable-length array in
    such an operand, if the bound has a side effect. For example,
    <<sizeof(sizeof(int[n++]))>> and <<alignof(int[n++])>> increment <<n>> with GCC,
    and do not change it with Clang
    (<https://github.com/SkyLabsAI/BRiCk/issues/793>).

    Tests with GCC 9.4, 14 and 15.2 show these details:
    - GCC can evaluate the bound also if the evaluation does not reach the
      operand. For example, <<b && sizeof(sizeof(int[n++]))>> increments <<n>> if
      <<b>> is <<false>>.
    - GCC does the same for a bound in each other type or constant, such as
      <<decltype(sizeof(int[n++]))>> or <<f<sizeof(int ( * )[n++])>()>>.
    - GCC does not evaluate a bound that has no side effect. For example,
      <<sizeof(sizeof(int[1 / x]))>> has no undefined behavior if <<x>> is 0.

    For <<sizeof>>, the C standard also permits both results: if the value of a
    bound in the operand does not change the size, then it is unspecified if the
    bound is evaluated (C17 6.7.6.2p5).

    The rules for <<sizeof>> and <<alignof>> have the premise
    [unevaluated_operand], which refuses an operand if a bound in it has a side
    effect. This premise is not sufficient, because the evaluation does not
    always reach the operand, and cpp2v simplifies types and constants. For
    example, the type <<decltype(sizeof(int[n++]))>> is [Tulong]. Thus, if there
    are bounds [b1], [b2], ... in the source of a function, cpp2v prints the check
    <<alignof(char[b1][b2]...)>> before the body: [Sseq [Sexpr check; body]]. For
    the bounds in the member initializers of a constructor, cpp2v also prints the
    check in each initializer [e]: [Ecomma check e]. The check has no effect, but
    its rule refuses the bounds with a side effect, so that proofs of the function
    stop. The check does not contain the bounds that the declaration of a
    variable or a <<typedef>> evaluates ([Dvla_bounds]).

    In two cases, a check is not sufficient, and cpp2v refuses the translation
    unit:
    - An attribute has an array bound that is not a decimal literal, for example
      <<int __attribute__((aligned(sizeof(int ( * )[n++]))))>>. GCC evaluates the
      bound also if it ignores the attribute. The AST does not have the arguments
      of all attributes.
    - A <<constexpr>> function has a bound with a side effect. This includes the
      functions that are implicitly <<constexpr>>, such as the call operators of
      lambdas. GCC evaluates the bound also in a constant expression, but Clang
      does not. Thus the two compilers can compute different constants, and the
      AST has only the constant of Clang. *)

(** ** The bounds in an operand *)

(** [type_vla_bounds t] and [expr_vla_bounds e] are the bounds of the
    variable-length arrays that [t] or [e] shows, including those in other
    bounds. The type of a variable does not count, because GCC evaluated its
    bounds where the variable is declared. A <<typedef>> has the same property,
    but the AST does not show that a type comes from a <<typedef>>. These
    functions do not enter names, lambdas and statement expressions. *)
Fixpoint type_vla_bounds (t : type) : list Expr :=
  match t with
  | Tvariable_array t e => e :: expr_vla_bounds e ++ type_vla_bounds t
  | Tptr t | Tref t | Trv_ref t | Tarray t _ | Tincomplete_array t
  | Tqualified _ t | Trealigned _ t | Tattributed _ t => type_vla_bounds t
  | Tmember_pointer t1 t2 => type_vla_bounds t1 ++ type_vla_bounds t2
  | Tfunction (FunctionType t ts) => type_vla_bounds t ++ flat_map type_vla_bounds ts
  | Tdecltype e | Texprtype e => expr_vla_bounds e
  | _ => []
  end

with expr_vla_bounds (e : Expr) : list Expr :=
  let exprs := flat_map expr_vla_bounds in
  let opt := from_option expr_vla_bounds [] in
  match e with
  | Esizeof (inl t) _ | Ealignof (inl t) _ | Etypeid (inl t) _
  | Eoffsetof t _ _ | Eunsupported _ t => type_vla_bounds t
  | Eexplicit_cast _ t e | Epseudo_destructor _ t e | Eva_arg e t =>
      type_vla_bounds t ++ expr_vla_bounds e
  | Esizeof (inr e) _ | Ealignof (inr e) _ | Etypeid (inr e) _
  | Eunresolved_unop _ e | Eunresolved_member e _
  | Eunop _ e _ | Ederef e _ | Eaddrof e
  | Epreinc e _ | Epostinc e _ | Epredec e _ | Epostdec e _
  | Ebf_preinc e _ | Ebf_postinc e _ | Ebf_predec e _ | Ebf_postdec e _
  | Ecast _ e | Emember _ e _ _ _ | Ebitfield _ e _ _
  | Ebf_glvalue e | Ebf_andclean e | Eimplicit e | Eandclean e
  | Ematerialize_temp e _ | Einitlist_std e _ | Edelete _ _ _ e _
  | Ethrow _ _ e => expr_vla_bounds e
  | Eunresolved_binop _ e1 e2 | Ebinop _ e1 e2 _ | Esubscript e1 e2 _
  | Eassign e1 e2 _ | Eassign_op _ e1 e2 _
  | Ebf_assign e1 e2 _ | Ebf_assign_op _ e1 e2 _
  | Eseqand e1 e2 | Eseqor e1 e2 | Ecomma e1 e2 | Ebf_comma e1 e2
  | Emember_ignore _ e1 e2 | Earrayloop_init _ e1 _ _ e2 _ =>
      expr_vla_bounds e1 ++ expr_vla_bounds e2
  | Eif e1 e2 e3 _ | Ebf_if e1 e2 e3 _ =>
      expr_vla_bounds e1 ++ expr_vla_bounds e2 ++ expr_vla_bounds e3
  | Eif2 _ e1 e2 e3 e4 _ =>
      expr_vla_bounds e1 ++ expr_vla_bounds e2 ++ expr_vla_bounds e3 ++ expr_vla_bounds e4
  | Ecall e es | Eunresolved_member_call _ e es => expr_vla_bounds e ++ exprs es
  | Emember_call _ m e es =>
      (if m is inr f then expr_vla_bounds f else []) ++ expr_vla_bounds e ++ exprs es
  | Eunresolved_call _ es | Eoperator_call _ _ es | Econstructor _ es _
  | Elambda _ es | Eatomic _ es _ => exprs es
  | Eunresolved_parenlist ot es | Eunresolved_initlist ot es =>
      from_option type_vla_bounds [] ot ++ exprs es
  | Einitlist es oe _ => exprs es ++ opt oe
  | Einitlist_union _ oe _ => opt oe
  | Enew _ es _ t oe1 oe2 _ => exprs es ++ type_vla_bounds t ++ opt oe1 ++ opt oe2
  | _ => []
  end.

Definition vla_bounds (op : type + Expr) : list Expr :=
  match op with
  | inl t => type_vla_bounds t
  | inr e => expr_vla_bounds e
  end.

(** ** Side effects *)

(** [no_side_effect e] holds only if the evaluation of [e] has no side effect.
    It is [false] for all calls, for each expression that contains a volatile
    glvalue, and for each expression that this function does not know. It
    ignores the bounds of variable-length arrays in types: use [vla_bounds] for
    them. The operand of <<sizeof>> must have no side effect either, because
    Clang evaluates it if its type is a variable-length array. *)
Fixpoint no_side_effect (e : Expr) : bool :=
  negb (q_volatile (decompose_type (type_of e)).1) &&
  match e with
  | Evar _ _ | Eglobal _ _ | Eglobal_member _ _ | Eenum_const _ _ | Ethis _
  | Echar _ _ | Estring _ _ | Eint _ _ | Ebool _ | Efloat _ _ | Enull
  | Esizeof (inl _) _ | Ealignof (inl _) _ | Eoffsetof _ _ _ => true
  | Ecast (Cdynamic _ | Cunsupported _ _) _ => false
  | Ecast _ e
  | Eunop _ e _ | Ederef e _ | Eaddrof e | Emember _ e _ _ _ | Ebitfield _ e _ _
  | Eexplicit_cast _ _ e | Eimplicit e | Eandclean e
  | Ebf_glvalue e | Ebf_andclean e
  | Esizeof (inr e) _ | Ealignof (inr e) _ => no_side_effect e
  | Ebinop _ e1 e2 _ | Esubscript e1 e2 _
  | Eseqand e1 e2 | Eseqor e1 e2 | Ecomma e1 e2 | Ebf_comma e1 e2
  | Emember_ignore _ e1 e2 => no_side_effect e1 && no_side_effect e2
  | Eif e1 e2 e3 _ | Ebf_if e1 e2 e3 _ =>
      no_side_effect e1 && no_side_effect e2 && no_side_effect e3
  | _ => false
  end.

(** [unevaluated_operand op] holds if neither Clang nor GCC evaluates a part of
    [op], the operand of <<sizeof>>, <<alignof>> or <<noexcept>>: no bound of a
    variable-length array in [op] has a side effect. It holds for each operand
    without a variable-length array. *)
Definition unevaluated_operand (op : type + Expr) : bool :=
  forallb no_side_effect (vla_bounds op).
(* A goal must show the operand that it refuses, not <<false = true>>. *)
#[global] Arguments unevaluated_operand _ : simpl never, assert.
