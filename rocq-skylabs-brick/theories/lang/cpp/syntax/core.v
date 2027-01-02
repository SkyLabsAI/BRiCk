(*
 * Copyright (c) 2024-2025 BlueRock Security, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)

Require Import skylabs.lang.cpp.syntax.prelude.
Require Import Stdlib.Strings.PrimString.
Require skylabs.prelude.pstring.
Require Export skylabs.lang.cpp.syntax.preliminary.
Require Export skylabs.lang.cpp.syntax.overloadable.
Require Import skylabs.lang.cpp.syntax.notations.
Require Export skylabs.lang.cpp.syntax.literal_string.
From Stdlib Require Import PrimInt63.

#[local] Set Primitive Projections.

#[local] Notation EqDecision1 T := (∀ (A : Set), EqDecision A -> EqDecision (T A)) (only parsing).
#[local] Notation EqDecision2 T := (∀ (A : Set), EqDecision A -> EqDecision1 (T A)) (only parsing).
#[local] Notation EqDecision3 T := (∀ (A : Set), EqDecision A -> EqDecision2 (T A)) (only parsing).
#[local] Tactic Notation "solve_decision" := intros; solve_decision.

(** ** Naming conventions

    Practically speaking, the entire abstract syntax tree of C++ is mutually recursive
    including names, types, expressions, and statements.

    In some instances, e.g. <<function_type_>> below, we generalize certain type
    constructors in order to expose [Functor] or traversable structure on them.
    When we do this, we name these types with an <_> suffix, e.g. <<function_type_>>.
    The "standard instantiations" of these, e.g. <<function_type_ type>>, are given
    the name without the suffix, e.g. <<Abbreviation function_type := (function_type_ type).>>

    **Historical note**
    Previously, there were also, e.g. <<Expr' : lang.t -> Set>>, which used types to
    distinguish between templated terms (sometimes referred to as "meta terms", see
    [mcore.v]) and normal terms. The use of <lang.t> has been removed, and therefore
    <<'>>d definitions and notations should be removed.
 *)


(** ** Function types *)
(**
TODO: Prefer [function_type] over [functype]. This is complicated by
the several function-like things in the language, with quirky rules
(e.g., member functions may be adorned with qualifiers governing how
<<this>> works and constructors/destructors aren't member functions).
*)
Record function_type_ {decltype : Set} : Set := FunctionType {
  ft_cc : calling_conv;
  ft_arity : function_arity;
  ft_return : decltype;
  ft_params : list decltype;
}.
Add Printing Constructor function_type_.
#[global] Arguments function_type_ : clear implicits.
#[global] Arguments FunctionType {_ _ _} _ _ : assert.
#[global] Instance function_type__inhabited {A : Set} {_ : Inhabited A} : Inhabited (function_type_ A).
Proof. solve_inhabited. Qed.
#[global] Instance function_type__eq_dec {A : Set} {_ : EqDecision A} : EqDecision (function_type_ A).
Proof. solve_decision. Defined.

Module function_type.
  Import UPoly.
  Definition existsb {decltype : Set} (f : decltype -> bool)
      (ft : function_type_ decltype) : bool :=
    f ft.(ft_return) || existsb f ft.(ft_params).

  Definition fmap {decltype decltype' : Set} (f : decltype -> decltype')
    (ft : function_type_ decltype) : function_type_ decltype' :=
    @FunctionType _ ft.(ft_cc) ft.(ft_arity) (f ft.(ft_return)) (f <$> ft.(ft_params)).
  #[global] Arguments fmap _ _ _ & _ : assert.
  #[global] Hint Opaque fmap : typeclass_instances.

  #[universes(polymorphic)]
  Definition traverse@{u | } {F : Set -> Type@{u}} `{!FMap F, !MRet F, AP : !Ap F}
  {decltype decltype' : Set} (f : decltype -> F decltype')
  (ft : function_type_ decltype) : F (function_type_ decltype') :=
    @FunctionType _ ft.(ft_cc) ft.(ft_arity)
                                    <$> f ft.(ft_return) <*> traverse (T:=eta list) f ft.(ft_params).
  #[global] Arguments traverse _ _ _ _ _ _ & _ _ : assert.
  #[global] Hint Opaque traverse : typeclass_instances.
End function_type.

Module function_qualifiers.
  (* This is a compressed tuple.
     - <<l>> means <<&>>
     - <<r>> means <<&&>>
     - <<c>> means <<const>>
     - <<v>> means <<volatile>>
   *)
  Variant t : Set :=
  | N   | Nl   | Nr
  | Nc  | Ncl  | Ncr
  | Nv  | Nvl  | Nvr
  | Ncv | Ncvl | Ncvr.

  Definition is_const (a : t) :=
    match a with
    | Nc | Ncl | Ncr | Ncv | Ncvl | Ncvr => true
    | _ => false
    end.
  Definition is_volatile (a : t) :=
    match a with
    | Nv | Nvl | Nvr | Ncv | Ncvl | Ncvr => true
    | _ => false
    end.

  (* we use [Prvalue] to represent no annotation *)
  Definition vc_of (a : t) : ValCat :=
    match a with
    | N | Nc | Nv | Ncv => Prvalue
    | Nl | Ncl | Nvl | Ncvl => Lvalue
    | Nr | Ncr | Nvr | Ncvr => Xvalue
    end.

  Definition mk (const volatile : bool) (vc : ValCat) : t :=
    match const , volatile , vc with
    | false , false , Prvalue => N
    | false , false , Lvalue => Nl
    | false , false , Xvalue => Nr
    | false , true  , Prvalue => Nv
    | false , true  , Lvalue => Nvl
    | false , true  , Xvalue => Nvr
    | true  , false , Prvalue => Nc
    | true  , false , Lvalue => Ncl
    | true  , false , Xvalue => Ncr
    | true  , true  , Prvalue => Ncv
    | true  , true  , Lvalue => Ncvl
    | true  , true  , Xvalue => Ncvr
    end.

  Definition join (a b : t) : t :=
    mk (is_const a || is_const b) (is_volatile a || is_volatile b)
      match vc_of a , vc_of b with
      | Prvalue , b => b
      | a , Prvalue => a
      | a , _ => a
      end.

  #[global] Instance t_eq_dec : EqDecision t.
  Proof. solve_decision. Defined.
  #[global] Instance t_inhabited : Inhabited t.
  Proof. solve_inhabited. Qed.

  #[prefix="", only(tag)] derive t.

  #[local] Definition tag_prim (x : t) : PrimInt63.int :=
    match x with
    | N => 1
    | Nl => 2
    | Nr => 3
    | Nc => 4
    | Ncl => 5
    | Ncr => 6
    | Nv => 7
    | Nvl => 8
    | Nvr => 9
    | Ncv => 10
    | Ncvl => 11
    | Ncvr => 12
    end%uint63.

  Definition compare (a b : t) : comparison :=
    PrimInt63.compare (tag_prim a) (tag_prim b).

  Definition to_type_qualifiers (f : t) : type_qualifiers :=
    match f with
    | N | Nl | Nr => QM
    | Nc | Ncl | Ncr => QC
    | Nv | Nvl | Nvr => QV
    | Ncv | Ncvl | Ncvr => QCV
    end.
End function_qualifiers.

Module cast_style.
  Variant t : Set :=
  | functional
  | c
  | static | dynamic | reinterpret | const.

  #[global] Instance t_eq_dec : EqDecision t.
  Proof. solve_decision. Defined.
  #[global] Instance t_inhabited : Inhabited t.
  Proof. repeat constructor. Qed.

  #[prefix="", only(tag)] derive t.
  Definition compare (a b : t) : comparison :=
    Pos.compare (tag a) (tag b).
End cast_style.

(** ** Attributes *)
Module attr.
  (**
  The attributes of a declaration or a type, as cpp2v records them.

  cpp2v preserves every attribute except those without effect on the
  abstract machine (e.g. <<[[nodiscard]]>>, <<always_inline>>,
  <<visibility>>; see [isNoOpAttr] in cpp2v), so that a new or unexpected
  attribute is not silently dropped. Attributes that BRiCk does
  not model are recorded as [Other kind pretty], where [kind] is the name of
  clang's attribute kind (e.g. <<Section>> for every spelling of the
  attribute; <<CXX11NoReturn>> and <<NoReturn>> are distinct kinds) and
  [pretty] the attribute as clang prints it, arguments included (e.g.
  <<__attribute__((section(".cpulocal")))>>), or the empty string for an
  implicit attribute, which has no spelling.

  [supported] reports every [Other] attribute. The program logic does not
  interpret them yet: it is up
  to the attributes that get a model to add a constructor here.
  *)
  Variant t : Set :=
  | Other (kind : PrimString.string) (pretty : PrimString.string).
  #[global] Instance t_eq_dec : EqDecision t.
  Proof. solve_decision. Defined.

End attr.

(** ** Structured names *)
(** The kinds of the parameters of a function template. *)
Inductive param_kind_ {type : Set} : Set :=
| Ktype
| Kvalue (_ : type)
| Ktemplate (_ : list param_kind_)
| Kpack (_ : param_kind_).
#[global] Arguments param_kind_ : clear implicits.

(** A conversion function records its target type. A function template
    records its parameter kinds and, except for constructors, its return type. *)
Variant signature_origin_ {type : Set} : Set :=
| SigPlain
| SigC (* A function with C linkage as the scope of its local entities. *)
| SigConversion (t : type)
| SigTemplate (ret : option type) (ks : list (param_kind_ type)). (* [None] for constructors *)
#[global] Arguments signature_origin_ : clear implicits.

(** Parameter types omit their outer cv-qualifiers. An instance uses the
    signature of its function template, with parameters numbered from zero. *)
Record signature_ {type : Set} : Set := Signature {
  sig_params : list type;
  sig_arity : function_arity;
  sig_quals : function_qualifiers.t;
  sig_origin : signature_origin_ type;
}.
#[global] Arguments signature_ : clear implicits.
#[global] Arguments Signature {_} _ _ _ _.

#[global] Instance param_kind__inhabited {A : Set} : Inhabited (param_kind_ A).
Proof. exact (populate Ktype). Qed.
#[global] Instance param_kind__eq_dec {A : Set} {_ : EqDecision A} : EqDecision (param_kind_ A).
Proof.
  unfold EqDecision, RelDecision. fix rec 1. intros. unfold Decision.
  decide equality; solve_decision.
Defined.
#[global] Instance signature_origin__inhabited {A : Set} : Inhabited (signature_origin_ A).
Proof. exact (populate SigPlain). Qed.
#[global] Instance signature_origin__eq_dec {A : Set} {_ : EqDecision A} : EqDecision (signature_origin_ A).
Proof. solve_decision. Defined.
#[global] Instance signature__inhabited {A : Set} : Inhabited (signature_ A).
Proof. solve_inhabited. Qed.
#[global] Instance signature__eq_dec {A : Set} {_ : EqDecision A} : EqDecision (signature_ A).
Proof. solve_decision. Defined.

(** An atomic name is one component of a path. *)
Inductive atomic_name : Set :=
| Nid (_ : ident)
| Nctor
| Ndtor
| Nop (_ : OverloadableOperator)
| Nop_conv
| Nop_lit (_ : ident)

(** Unnamed things *)
| Nanon (_ : N)
  (* an anonymous namespace. Specialized b/c they are re-declarable so
     their position is not relevant *)
| Nanonymous
  (* When entities are not named, we use a heuristic that picks the
     first named declaration of the type or the first named field.
     It is important that we distinguish these from [Nid n] because
     [n] is a *type name* while the identifiers in these declarations
     are object names. Effectively in [Nfirst_decl "x"], the name
     of the type is <<decltype(x)>>.
   *)
| Nfirst_decl (_ : ident)
| Nfirst_child (_ : ident)

(** With a unit id, [Nstatic] marks the outermost component with internal
    linkage, even in a header. At global or namespace scope, [Nanon] always
    carries this mark because its index depends on the included headers.
    In that case [unit] is empty if no unit id is given. *)
| Nstatic (unit : PrimString.string) (c : atomic_name)

(** Errors *)
| Nunsupported_atomic (_ : PrimString.string).

Inductive name : Set :=
| Ninst (c : name) (_ : list temp_arg)
| Nglobal (c : atomic_name)	(* <<::c>> *)
| Ndependent (t : type) (* <<typename t>> *)
| Nscoped (n : name) (c : atomic_name)	(* <<n::c>> *)
| Nfunction (n : name) (s : signature_ type)
(** When [n] loses information, [key] distinguishes the entity. It is the
    mangled name or, for a template pattern, the declaration printed by Clang. *)
| Nkeyed (n : name) (key : PrimString.string)
| Nunsupported (_ : PrimString.string)

(** Template arguments
    - <<int>> would be represented as [Atype Tint]
    - <<1>> would be represented as [Avalue (Eint 1 Tint)]
    - <<int, char>> as the instantiation of a template parameter pack
      would be represented as [Apack [Atype Tint; Atype Tchar]].
      C++ requires these to be uniform, i.e. you can not mix [Avalue] and [Atype].
      We can enforce this if we want in the future.
    - <<T>> for <<T>> of template type would be represented as [Atemplate T]
    - <<T>> for <<T>> of template-template parameter would be represented
      as [Atemplate_param "T"]

    TODO: [Atemplate_param] could be removed if we had a [name] constructor
          that could represent a parameter. It's possible that we could capture
          this with [Ndependent (Tparam "T")].
          "T" is not a type, but it is a type-level name.
 *)
with temp_arg : Set :=
| Atype (_ : type)
| Avalue (_ : Expr)
| Apack (_ : list temp_arg) (* See <https://en.cppreference.com/w/cpp/language/pack> *)
| Atemplate (_ : name)
| Atemplate_param (_ : ident)
| Aunsupported (_ : PrimString.string)

(** ** Types *)
(**
NOTE: We could eliminate [Tresult_unop], [Tresult_binop] using
[Tresult_call] because the evaluation order distinction between
operators and operator calls does not matter for typing purposes. We
do things this way for consistency, and to keep the components of
substitutions small.
*)

with type : Set :=
| Tparam (_ : ident)
| Tpack_expansion (_ : type)
| Tresult_param (_ : ident)
| Tresult_global (on : name)
| Tresult_unop (_ : RUnOp) (_ : type)
| Tresult_binop (_ : RBinOp) (_ _ : type)
| Tresult_call (on : name) (_ : list type)
| Tresult_member_call (on : name) (_ : type) (_ : list type)
| Tresult_parenlist (_ :type) (_ : list type)
| Tresult_member (_ : type) (_ : name)
| Tauto (* this is a place-holder type *)

| Tptr (t : type)
| Tref (t : type)
| Trv_ref (t : type)
| Tnum (sz : int_rank.t) (sgn : signed)
| Tchar_ (_ : char_type.t)
| Tvoid
| Tarray (t : type) (n : N)
| Tincomplete_array (t : type)
| Tvariable_array (t : type) (e : Expr)
| Tnamed (gn : name)
| Tenum (gn : name)
| Tfunction (t : function_type_ type)
| Tbool
| Tmember_pointer (gn : (* classname *)type) (t : type)
| Tfloat_ (_ : float_type.t)
| Tqualified (q : type_qualifiers) (t : type)
| Trealigned (align : N) (t : type)
  (* ^^ an object of type [t] whose address is only known to be [align]-byte
     aligned, e.g. a field of a packed record. Its size and value
     representation are those of [t]. cpp2v puts it around array element types
     and inside qualifiers. *)
| Tnullptr
| Tarch (osz : option bitsize) (name : PrimString.string)
| Tdecltype (_ : Expr)
  (* ^^ this is <<decltype(e)>> when <<e>> is an expression, including a parenthesized expression.
     (2) in <https://en.cppreference.com/w/cpp/language/decltype>
   *)
| Texprtype (_ : Expr)
  (* ^^ this is <<decltype(e)>> when <<e>> is a variable reference
     (1) in <https://en.cppreference.com/w/cpp/language/decltype>
   *)
| Tattributed (attrs : list attr.t) (t : type)
  (* ^^ [t] with the attributes [attrs] (type attributes, and the attributes
     of the typedef that names [t]). The program logic treats it as opaque,
     like [Tunsupported], for now. *)
| Tunsupported (_ : PrimString.string)

(** ** Expressions *)
(**
NOTE: We need both unresolved operators and unresolved calls because
operators like <<a = b>> use a different evaluation order than calls
like <<operator=(a, b)>>.

We use the [Eunresolved_] prefix for constructors whose C++ meaning is
deferred to template substitution.
*)
with Expr : Set :=
| Eparam (_ : ident)
| Eunresolved_global (_ : name)
| Eunresolved_sizeof_pack (_ : ident) (t : type)
| Eunresolved_unop (_ : RUnOp) (e : Expr)
| Eunresolved_binop (_ : RBinOp) (l r : Expr)
| Eunresolved_call (on : name) (_ : list Expr)
| Eunresolved_member_call (on : name) (_ : Expr) (_ : list Expr)
(**
<<Eunresolved_parenlist (Some T) [arg1;…;argN]>> is the initializer
for an uninstantiated direct initializer list declaration <<T
var(arg1,…,argN)>> with dependent type <<T>>. Making the type optional
simplifies cpp2v---we set it from context in ../mparser.v.
*)
| Eunresolved_parenlist (_ : option type) (_ : list Expr)
| Eunresolved_initlist (_ : option type) (_ : list Expr)
| Eunresolved_member (_ : Expr) (_ : name)
| Eunresolved_string_literal (character_type : type)

(**
NOTE: We might need to support template parameters as object names in
a few constructors (by carrying <<Expr ≈ Eparam + Eglobal>> instead of
<<name>>).
*)

| Evar (_ : localname) (_ : type)
| Eenum_const (gn : name) (_ : ident)
| Eglobal (on : name) (_ : type)
(**
[Eglobal_member gn t] represents <<&gn>> where <<gn>>
is a non-static member of a class, e.g. a field or method.
We distinguish this from [Eaddrof (Eglobal gn)] because,
when [gn] refers to a member, <<&gn>> is not a well-formed
program because, in part, C++ has no type for references to members.
*)
| Eglobal_member (gn : name) (ty : type)

| Echar (c : N) (t : type)
| Estring (s : literal_string.t) (t : type)
| Eint (n : Z) (t : type)
| Ebool (b : bool)
| Efloat (ft : float_type.t) (_ : float_type.car ft)
| Eunop (op : UnOp) (e : Expr) (t : type)
| Ebinop (op : BinOp) (e1 e2 : Expr) (t : type)
| Ederef (e : Expr) (t : type)
| Eaddrof (e : Expr)
| Eassign (e1 e2 : Expr) (t : type)
| Eassign_op (op : BinOp) (e1 e2 : Expr) (t : type)
| Epreinc (e : Expr) (t : type)
| Epostinc (e : Expr) (t : type)
| Epredec (e : Expr) (t : type)
| Epostdec (e : Expr) (t : type)
| Eseqand (e1 e2 : Expr)
| Eseqor (e1 e2 : Expr)
| Ecomma (e1 e2 : Expr)
| Ecall (f : Expr) (es : list Expr)
| Eexplicit_cast (c : cast_style.t) (_ : type) (e : Expr)
| Ecast (c : Cast) (e : Expr)
| Emember (arrow : bool) (obj : Expr) (f : atomic_name) (mut : bool) (t : type)
(**
[Ebitfield arrow obj f t] is the access <<obj.f>> (<<obj->f>> if [arrow]) to
the bit-field [f] of declared type [t]. cpp2v emits it, rather than
[Emember], for every bit-field access. Static typing treats it like
[Emember arrow obj (Nid f) false t], but no rule gives it a pointer: see
[wp_bitfield_glval] in ../logic/wp.v.
*)
| Ebitfield (arrow : bool) (obj : Expr) (f : ident) (t : type)
(**
Bit-field glvalues and their consumers have their own nodes, so that the
semantics can tell them apart by their head constructor (see
[wp_bitfield_glval] in ../logic/wp.v). cpp2v emits them following Clang
(<<Expr::refersToBitField()>>), which follows when C++ says that the result
of an expression is a bit-field (<https://eel.is/c++draft/expr.cond#5>,
<https://eel.is/c++draft/expr.comma#1>, <https://eel.is/c++draft/expr.ass#1>,
<https://eel.is/c++draft/expr.pre.incr#1>):

- [Ebf_comma], [Ebf_if], [Ebf_assign], [Ebf_assign_op], [Ebf_preinc] and
  [Ebf_predec] are [Ecomma], [Eif], [Eassign], [Eassign_op], [Epreinc] and
  [Epredec] when their result is a bit-field glvalue;
- [Ebf_glvalue e] is an arm [e] of an [Ebf_if] that is an ordinary glvalue
  or a throw-expression; it occurs nowhere else;
- [Ebf_andclean e] is [Eandclean e], the cleanup of the temporaries of a
  full-expression, when [e] is a bit-field glvalue;
- [Ebf_postinc] and [Ebf_postdec] are [Epostinc] and [Epostdec] on a
  bit-field glvalue, and [Cl2r_bitfield] is [Cl2r] on one.

Static typing treats each node like the standard node it mirrors, and
[Ebf_glvalue e] like [e].
*)
| Ebf_glvalue (e : Expr)
| Ebf_andclean (e : Expr)
| Ebf_comma (e1 e2 : Expr)
| Ebf_if (e1 e2 e3 : Expr) (t : type)
| Ebf_assign (e1 e2 : Expr) (t : type)
| Ebf_assign_op (op : BinOp) (e1 e2 : Expr) (t : type)
| Ebf_preinc (e : Expr) (t : type)
| Ebf_predec (e : Expr) (t : type)
| Ebf_postinc (e : Expr) (t : type)
| Ebf_postdec (e : Expr) (t : type)
| Emember_ignore (arrow : bool) (obj : Expr) (res : Expr)
| Emember_call (arrow : bool) (method : MethodRef_ name type Expr) (obj : Expr) (args : list Expr)
| Eoperator_call (_ : OverloadableOperator) (_ : operator_impl.t name type) (_ : list Expr)
| Esubscript (e1 : Expr) (e2 : Expr) (t : type)
| Esizeof (_ : type + Expr) (t : type)
| Ealignof (_ : type + Expr) (t : type)
(**
[Etypeid op t] is <<typeid(op)>> ([expr.typeid]); [t] is the type of the
result, the lvalue <<const std::type_info>>.

- [inl ty] is a type operand, or an expression operand that is not
  potentially evaluated. For the latter, cpp2v prints the static type of the
  expression instead. In both cases, cpp2v prints the canonical type with
  references and top-level cv-qualifiers removed ([expr.typeid]/5–7), so
  that two <<typeid>>s of the same type carry syntactically equal types.
- [inr e] is only used for a potentially-evaluated operand, i.e. a glvalue
  of polymorphic class type ([expr.typeid]/4).
*)
| Etypeid (_ : type + Expr) (t : type)
(**
NOTE: [Eoffsetof] carries a type instead of a name to support
dependent types.
Should be [gn : classname]
*)
| Eoffsetof (gn : type) (_ : ident) (t : type)
| Econstructor (on : name) (args : list Expr) (t : type)
| Einherited_constructor (on : name) (args : list ident) (t : type)
  (* ^^ this is a direct dispatch constructor and can not be represented within C++ itself.
     Morally, this looks like the following:
     <<
     struct DATA {};
     struct C {
       DATA d;
     };
     struct D : C {
        using C::C;
        // sketch implementation of the inherited constructor
        D(DATA x):C(x) {} // << no separate constructor for C is called here, the arguments are used
                          //    directly from the function. In BRiCk's interpretation, the arguments
                          //    are pre-materialized
     };
     >>
   *)
| Elambda (_ : name) (captures : list Expr)
| Eimplicit (e : Expr)
| Eimplicit_init (t : type)
| Eif (e1 e2 e3 : Expr) (t : type)
| Eif2  (n : N) (common cond thn els : Expr) (_ : type)
| Ethis (t : type)
| Enull
| Einitlist (args : list Expr) (default : option Expr) (t : type)
| Einitlist_union (_ : atomic_name) (_ : option Expr) (t : type)
(**
[Einitlist_std backing t] is the implicit construction of the
<<std::initializer_list<E>>> object of type [t] that refers to the backing
array [backing] (of type <<const E[N]>>).
See <https://eel.is/c++draft/dcl.init.list#5>; in clang this is
[CXXStdInitializerListExpr].

The expression is always a prvalue of class type, so it is consumed by
[wp_init]; see [wp_init_initlist_std] in ../logic/expr.v.
*)
| Einitlist_std (backing : Expr) (t : type)

(* [cleanup] is the deallocation function that Clang selected for the case
   that the initialization exits by an exception (see [new_cleanup.t]). The
   new-expression calls it then, if [abi.unwind] is [true]. [cleanup] is
   [None] if the lookup of Clang finds no such function; then the storage
   is not freed (<https://eel.is/c++draft/expr.new#27>). *)
| Enew (new_fn : name * type) (new_args : list Expr) (pass_align : new_form)
  (alloc_ty : type) (array_size : option Expr) (init : option Expr)
  (cleanup : option (new_cleanup.t name type))
(* [is_global] is [true] for <<::delete>>, which looks up the deallocation
   function only in the global scope (<https://eel.is/c++draft/expr.delete#8>).
   [del_fn] alone cannot tell: for <<delete p>> where <<p>>'s static type has
   no member <<operator delete>>, it is the same global function. *)
| Edelete (is_array : bool) (is_global : bool) (del_fn : name) (arg : Expr) (deleted_type : type)
| Eandclean (e : Expr)
| Ematerialize_temp (e : Expr) (vc : ValCat)
  (* ^^ [Ematerialize_temp] is can be an lvalue in the following program:
     <<
     int x[10];
     static_cast<int*const&>(x);
     >>
     (this is true at least in c++11)
   *)
(**
[Eextended_temp e vc owner] is a temporary, like [Ematerialize_temp e vc], that
lives longer than its full-expression, because it is bound to a reference
(<https://eel.is/c++draft/class.temporary#6>) or is in the initializer of a
range-based <<for>> (<https://eel.is/c++draft/class.temporary#7>). For example,
in <<const S &s = S{6};>> the temporary lives as long as <<s>>.

The evaluation initializes the temporary where the node is, so the node can be
anywhere in the initializer: in an operand of a conditional, or between the
elements of an initializer list. The end of the full-expression does not
destroy the temporary. [owner] says what does (see [temp_owner]): for
[Automatic], the end of the scope of the variable whose initializer contains
the node, in the reverse order of the completion of the constructions
(<https://eel.is/c++draft/class.temporary#11>).

No rule in ../logic covers this node yet, so a proof that reaches it is stuck.
[Ematerialize_temp] is not a substitute: it destroys the temporary too early.
*)
| Eextended_temp (e : Expr) (vc : ValCat) (owner : temp_owner)
| Eatomic (op : AtomicOp) (args : list Expr) (t : type)
| Estmt (_ : Stmt) (_ : type)
| Eva_arg (e : Expr) (t : type)
  (**
  TODO: We may have to adjust cpp2v: Either [Eva_arg] should carry a
  decltype, or [valcat_of] in cpp2v-core and [decltype.of_expr] here
  are unnecessarily complicated.

  TODO: [Eva_arg _ Tdependent]

  Docs for <<__builtin_va_arg>>.
  https://clang.llvm.org/docs/LanguageExtensions.html#builtin-functions
  *)
| Epseudo_destructor (is_arrow : bool) (t : type) (e : Expr)
| Earrayloop_init (oname : N) (src : Expr) (level : N) (length : N) (init : Expr) (t : type)
| Earrayloop_index (level : N) (t : type)
| Eopaque_ref (name : N) (t : type)
(**
[Ethrow ty elide init] is the throw-expression <<throw e>> ([expr.throw],
<https://eel.is/c++draft/expr.throw#2>). The expression is a prvalue of
type <<void>>.

- [ty] is the type of the exception object: the type of the operand after
  the array-to-pointer and function-to-pointer conversions, without
  top-level cv-qualifiers.
- [init] is the initializer of the exception object: the operand with the
  conversions that copy-initialize an object of type [ty] from it. For a
  class type, [init] is the call of the constructor that Clang selected
  for the copy or move, or the operand itself if the operand is a prvalue of
  type [ty]. [init] is a prvalue of type [ty], as the initializer of a
  variable of type [ty] is.
- [elide] is [Some x] if the operand is the name of the automatic variable
  [x] and an implementation can omit the copy or move, and construct [x]
  directly into the exception object
  (<https://eel.is/c++draft/class.copy.elision#1.2>). Then [init] is the
  call of the constructor that an implementation can omit.

The storage of the exception object is allocated in an unspecified way
(<https://eel.is/c++draft/except.throw#4>). The alignment of that storage
is a property of the ABI, and the syntax does not have it. [ty] has no
alignment from a typedef.

[Erethrow] is <<throw;>>, which throws the currently handled exception
again (<https://eel.is/c++draft/expr.throw#3>).

In a template, the operand of [Ethrow] can be type-dependent. Then [init]
is the operand without the initialization, and [ty] comes from the type of
the operand as above: for an operand of type [T[3]], it is
[Tdecay_type (Tarray T 3) (Tptr T)].

These expressions have no semantics: no rule of the program logic applies
to them, and [supported.v] reports them as unsupported.
*)
| Ethrow (ty : type) (elide : option localname) (init : Expr)
| Erethrow
| Eunsupported (s : PrimString.string) (t : type)

with Stmt : Set :=
| Sseq    (_ : list Stmt)
| Sdecl   (_ : list VarDecl)

| Sif     (init : option Stmt) (decl : option VarDecl) (test : Expr) (thn els : Stmt)
  (* ^^ if (init; decl) { ... } else { ... }
     the test is the expressions
   *)
| Sif_consteval (_ _ : Stmt)

| Swhile  (_ : option VarDecl) (_ : Expr) (_ : Stmt)
  (** A declaration condition initializes a fresh variable before every test.
      The variable is in scope for the test, body, and increment. Its lifetime
      ends before the next initialization or on loop exit. *)
| Sfor (init : option Stmt) (decl : option VarDecl) (test incr : option Expr)
       (body : Stmt)
| Sdo     (_ : Stmt) (_ : Expr)

| Sswitch (_ : option Stmt) (_ : option VarDecl) (_ : Expr) (_ : Stmt)
| Scase   (_ : SwitchBranch)
| Sdefault

| Sbreak
| Scontinue

| Sreturn (_ : option Expr)
| Sreturn_nrvo (x : localname) (_ : Expr)
  (* ^^ <<return x;>> where [x] names an automatic variable whose copy or move
     into the returned object may be elided (named return value optimization,
     <https://eel.is/c++draft/class.copy.elision#1.1>). The expression is the
     constructor call that an implementation may elide. *)

| Sexpr   (_ : Expr)

| Sattr (_ : list ident) (_ : Stmt)

| Sasm (_ : PrimString.string) (volatile : bool)
       (inputs : list (ident * Expr))
       (outputs : list (ident * Expr))
       (clobbers : list ident)

| Slabeled (_ : ident) (_ : Stmt)
| Sgoto (_ : ident)
(**
[Stry fn_try body handlers] is <<try body handler-seq>>
(<https://eel.is/c++draft/except.pre>). An exception that the execution of
[body] throws is given to the first handler of [handlers] that matches the
type of the exception object (<https://eel.is/c++draft/except.handle#3>,
<https://eel.is/c++draft/except.handle#4>). See [Handler_] for a handler.

[fn_try] is [true] for a function-try-block, the form
<<f() try { ... } catch (...) { ... }>> of a function body. Then the
statement is the body of a function, and:

- For a constructor or destructor, the handlers also apply to the
  exceptions of the member initializers, and of the destruction of the
  subobjects (<https://eel.is/c++draft/except.pre#4>). The initializers are
  not in [body]: they are the initializer list of the constructor.
- If control reaches the end of a handler of a constructor or destructor,
  the currently handled exception is thrown again. For other functions,
  control flows off the end of the function
  (<https://eel.is/c++draft/except.handle#14>).

cpp2v gives <<main>> an explicit <<return 0;>> after its body. The
function-try-block of <<main>> is thus the first statement of a sequence.

The program logic has no exceptions. Its rule [wp_try] (in
[logic/stmt.v]) runs [body] and does not use [handlers], and
[supported.v] reports the statement as partial.
*)
| Stry (fn_try : bool) (body : Stmt) (handlers : list (Handler_ type Expr Stmt))
| Sunsupported (_ : PrimString.string)

with VarDecl : Set :=
| Dvar (name : localname) (_ : type) (init : option Expr)
| Ddecompose (_ : Expr) (anon_var : ident) (_ : list BindingDecl)
  (* initialization of a function-local [static]. See https://eel.is/c++draft/stmt.dcl#3 *)
| Dinit (thread_safe : bool) (name : name) (_ : type) (init : option Expr)
| Dvla_bounds (bounds : list Expr)
  (* ^^ the evaluation of the array bounds of a variably modified type (GNU
     variable-length arrays in C++) where the type is declared: by a
     <<typedef>> or alias declaration such as <<typedef int A[n];>>, by
     the parameters of a function, such as <<int a[n]>>, at the start of
     its body, or by a variable whose type is, say, a pointer to a
     variable-length array, before the variable itself. [bounds] are the
     array bounds that the declaration evaluates: it evaluates them in
     order and binds no name, and each bound must be greater than zero
     (C11 6.7.6.2p5). *)

with BindingDecl : Set :=
| Bvar (name : localname) (_ : type) (init : Expr)
| Bbind (name : localname) (_ : type) (init : Expr)

(** ** Casts *)
with Cast : Set :=
| Cdependent (_ : type)
| Cbitcast (_ : type)
| Clvaluebitcast	(_ : type) (** TODO (FM-3431): Drop this constructor? *)
| Cl2r
| Cl2r_bitcast (_ : type)
| Cl2r_bitfield (** [Cl2r] on a bit-field glvalue: see [Ebf_glvalue] *)
| Cnoop (_ : type)
| Carray2ptr
| Cfun2ptr
| Cint2ptr (_ : type)
| Cptr2int (_ : type)
| Cptr2bool
| Cintegral (_ : type)
| Cint2bool
| Cfloat2bool
| Cfloat2int (_ : type)
| Cint2float (_ : type)
| Cfloat (_ : type) (* conversion between floating point types *)
| Cnull2ptr (_ : type)
| Cnull2memberptr (_ : type)
| Cbuiltin2fun (_ : type) (* OPTIMIZABLE? *)
| C2void

  (* These are just annotations on the underlying expression *)
| Cctor (_ : type)
| Cuser (* this is an annotation, the actual member call is the child node *)
| Cdynamic     (to : type)
| Cderived2base (path : list type) (END : type)
| Cbase2derived (path : list type) (END : type)
| Cderived2vbase (END : type)
(* If the sub-expression has type <START> then the arguments of
   [Cderived2base] and [Cbase2derived] contain the path between
   <START> and <END> from derived class to base class.
   For example, with
     ```c++
     class A {};
     class B : public A {};
     class C : public B {};
     class D : public C {};
     ```
     A cast from <<D>> to <<A>> will be [Cderived2base ["C";"B"] "A"].
     - <<C>> comes from the type of the sub-expression.
     A cast from <<A>> to <<D>> will be [Cbase2derived ["C";"B"] "D"].
     - <<A>> comes from the type of the sub-expression.

   [Cderived2vbase END] is a derived-to-base cast to <END>, a (direct
   or indirect) _virtual_ base class of <START>. A conversion to a base
   of a virtual base is a [Cderived2base] of a [Cderived2vbase]. For
   example, with
     ```c++
     class A {};
     class V : public A {};
     class L : public virtual V {};
     class M : public L {};
     ```
     A cast from <<M>> to <<V>> will be [Cderived2vbase "V"], and a
     cast from <<M>> to <<A>> will be [Cderived2base [] "A"] of
     [Cderived2vbase "V"].
 *)
| Cunsupported (_ : bs) (_ : type)
.

(** Template parameters
    - <<typename T>> would be represented as [Ptype "T"]
    - <<int X>> would be represented as [Pvalue "X" Tint]
    - <<template <typename T> class C>> would be represented as
      [Ptemplate "C" [Ptype "T"]]

    <<typename T...>> and <<int X...>> are not currently supported.
 *)
Inductive temp_param : Set :=
| Ptype (_ : ident)
| Pvalue (_ : ident) (_ : type)
| Ptemplate (_ : ident) (_ : list temp_param)
| Punsupported (_ : PrimString.string).

#[global] Arguments atomic_name : clear implicits.
#[global] Arguments Cast : clear implicits.
#[global] Arguments name : clear implicits.
#[global] Arguments temp_arg : clear implicits.
#[global] Arguments temp_param : clear implicits.
#[global] Arguments type : clear implicits.
#[global] Arguments Expr : clear implicits.
#[global] Arguments VarDecl : clear implicits.
#[global] Arguments BindingDecl : clear implicits.
#[global] Arguments Stmt : clear implicits.

#[global] Bind Scope cpp_name_scope with name.

Notation param_kind := (param_kind_ type).
Notation signature := (signature_ type).

(** Function template parameters use decimal indices in signatures. *)
Definition is_param_number (id : ident) : bool :=
  pstring.in_range_incl "0" "9" (PrimString.get id 0%uint63).

Module param_kind.
  Import UPoly.

  Fixpoint existsb {A : Set} (f : A -> bool) (k : param_kind_ A) : bool :=
    match k with
    | Ktype => false
    | Kvalue t => f t
    | Ktemplate ks => List.existsb (existsb f) ks
    | Kpack k => existsb f k
    end.

  #[universes(polymorphic)]
  Fixpoint traverse@{u | } {F : Set -> Type@{u}} `{!FMap F, !MRet F, AP : !Ap F}
      {A B : Set} (f : A -> F B) (k : param_kind_ A) : F (param_kind_ B) :=
    match k with
    | Ktype => mret Ktype
    | Kvalue t => Kvalue <$> f t
    | Ktemplate ks => Ktemplate <$> UPoly.traverse (T:=eta list) (traverse f) ks
    | Kpack k => Kpack <$> traverse f k
    end.
  #[global] Hint Opaque traverse : typeclass_instances.
End param_kind.

Module signature.
  Import UPoly.

  (** Parsing abbreviations let Rocq print the full name as a string. *)
  Abbreviation qual q ts := (Signature ts Ar_Definite q SigPlain) (only parsing).
  Abbreviation plain ts := (qual function_qualifiers.N ts) (only parsing).
  Abbreviation c := (@Signature type [] Ar_Definite function_qualifiers.N SigC) (only parsing).
  Abbreviation conv q t := (Signature [] Ar_Definite q (SigConversion t)) (only parsing).

  Definition is_template {A : Set} (s : signature_ A) : bool :=
    if s.(sig_origin) is SigTemplate _ _ then true else false.

  Definition existsb {A : Set} (f : A -> bool) (s : signature_ A) : bool :=
    List.existsb f s.(sig_params) ||
    match s.(sig_origin) with
    | SigPlain | SigC => false
    | SigConversion t => f t
    | SigTemplate ret ks => option.existsb f ret || List.existsb (param_kind.existsb f) ks
    end.

  (** Only parameter types lose their outer cv-qualifiers. *)
  #[universes(polymorphic)]
  Definition traverse@{u | } {F : Set -> Type@{u}} `{!FMap F, !MRet F, AP : !Ap F}
      {A B : Set} (normalize : B -> B) (f : A -> F B) (s : signature_ A) : F (signature_ B) :=
    (fun ts => Signature ts s.(sig_arity) s.(sig_quals))
      <$> traverse (T:=eta list) (fun t => normalize <$> f t) s.(sig_params)
      <*> match s.(sig_origin) with
          | SigPlain => mret SigPlain
          | SigC => mret SigC
          | SigConversion t => SigConversion <$> f t
          | SigTemplate ret ks =>
              SigTemplate <$> traverse (T:=eta option) f ret
                          <*> traverse (T:=eta list) (param_kind.traverse f) ks
          end.
  #[global] Hint Opaque traverse : typeclass_instances.
End signature.

Module temp_param.
  Import UPoly.
  Fixpoint existsb (f : type -> bool) (p : temp_param) : bool :=
    match p with
    | Ptype _ => false
    | Pvalue _ t => f t
    | Ptemplate _ ps => List.existsb (existsb f) ps
    | Punsupported _ => false
    end.

  Fixpoint fmap (f : type -> type) (p : temp_param) : temp_param :=
    match p with
    | Ptype id => Ptype id
    | Pvalue id t => Pvalue id (f t)
    | Ptemplate id ps => Ptemplate id (List.map (fmap f) ps)
    | Punsupported msg => Punsupported msg
    end.
  #[global] Arguments fmap _ & _ : assert.
  #[global] Hint Opaque fmap : typeclass_instances.

  Section traverse.
    #[local] Set Universe Polymorphism.
    #[local] Unset Auto Template Polymorphism.
    #[local] Unset Universe Minimization ToSet.
    Universe u.
    Context {F : Set -> Type@{u}} `{!FMap F, !MRet F, AP : !Ap F}.
    Context (f : type -> F type).

    Fixpoint traverse (p : temp_param) : F temp_param :=
      match p with
      | Ptype id => mret $ Ptype id
      | Pvalue id t => Pvalue id <$> f t
      | Ptemplate id ps =>
          Ptemplate id <$> UPoly.traverse (T:=eta list) (F:=F) traverse ps
      | Punsupported msg => mret $ Punsupported msg
      end.
    #[global] Hint Opaque traverse : typeclass_instances.
  End traverse.

End temp_param.

(** The representation of applied template type parameters,
    e.g.
    <<
    template<template<typename T> U> f() { U<int> ... };
    >>
    This notation effectively has type
    [[
    Tparam_inst : ident -> list temp_arg -> type
    ]]

    TODO: It might be desireable to promote this to a new constructor
 *)
Abbreviation Tparam_inst n args :=
  (Tnamed (Ninst (Ndependent (Tparam n)) args)).


#[global] Instance type_inhabited : Inhabited type.
Proof. solve_inhabited. Qed.
#[global] Instance atomic_name_inhabited : Inhabited atomic_name.
Proof. solve_inhabited. Qed.
#[global] Instance temp_param_inhabited : Inhabited temp_param.
Proof. solve_inhabited. Qed.
#[global] Instance Expr_inhabited : Inhabited Expr.
Proof. solve_inhabited. Qed.
#[global] Instance name_inhabited : Inhabited name.
Proof. apply populate, Nglobal, inhabitant. Qed.
#[global] Instance temp_arg_inhabited : Inhabited temp_arg.
Proof. apply populate, Atype, inhabitant. Qed.
#[global] Instance VarDecl_inhabited : Inhabited VarDecl.
Proof. solve_inhabited. Qed.
#[global] Instance BindingDecl_inhabited : Inhabited BindingDecl.
Proof. solve_inhabited. Qed.
#[global] Instance Stmt_inhabited : Inhabited Stmt.
Proof. apply populate, Sseq, nil. Qed.
#[global] Instance Cast_inhabited : Inhabited Cast.
Proof. apply populate, C2void. Qed.

#[global] Reserved Notation "x .:: y" (left associativity, at level 61).
(* Maybe not this one *)
(* #[global] Notation "x .:: y" := (Nscoped x%cpp_type (Nid y%pstring)) : cpp_type_scope. *)

#[global] Notation "x .:: y" := (Nscoped x%cpp_name y) : cpp_name_scope.
#[global] Notation "x .:: y" := (Nscoped x%cpp y) : cpp_scope.
#[global] Notation "x .:: y" := (Nscoped x%cpp_field y) : cpp_field_scope.

(* Notation to insert parameters inside names *)
#[global] Reserved Notation "p .<< a0 , .. , an >>"
  (at level 61, left associativity, format "p  .<<  a0 ,  .. ,  an  >>").

#[global] Notation "p .<< a0 , .. , an >>" := (Ninst p (@cons temp_arg a0 ( .. (@cons temp_arg an nil) .. )) ) : cpp_field_scope.
#[global] Notation "p .<< a0 , .. , an >>" := (Ninst p (@cons temp_arg a0 ( .. (@cons temp_arg an nil) .. )) ) : cpp_scope.
#[global] Notation "p .<< a0 , .. , an >>" := (Ninst p (@cons temp_arg a0 ( .. (@cons temp_arg an nil) .. )) ) : cpp_name_scope.
(* Maybe not this one *)
(* #[global] Notation "p .<< a0 , .. , an >>" := (Ninst p (@cons temp_arg a0 ( .. (@cons temp_arg an nil) .. )) ) : cpp_type_scope. *)


Module Cast.
  Definition existsb
    (T : type -> bool)
    (c : Cast) : bool :=
    match c with
    | Cdependent t
    | Cbitcast t
    | Clvaluebitcast t => T t
    | Cl2r => false
    | Cl2r_bitcast t => T t
    | Cl2r_bitfield => false
    | Cnoop t => T t
    | Carray2ptr
    | Cfun2ptr => false
    | Cint2ptr t
    | Cptr2int t => T t
    | Cptr2bool => false
    | Cderived2base path t
    | Cbase2derived path t => List.existsb T path || T t
    | Cderived2vbase t => T t
    | Cintegral t => T t
    | Cint2bool => false
    | Cfloat2bool => false
    | Cfloat2int t
    | Cint2float t
    | Cfloat t
    | Cnull2ptr t
    | Cnull2memberptr t
    | Cbuiltin2fun t
    | Cctor t => T t
    | C2void => false
    | Cuser => false
    | Cdynamic t => T t
    | Cunsupported _ t => T t
    end.

End Cast.

Definition is_implicit (e : Expr) : bool :=
  if e is Eimplicit _ then true else false.

Definition globname := name.	(** Type names *)
#[global] Bind Scope cpp_name_scope with globname.
Definition obj_name := name.	(** Function, data names *)
#[global] Bind Scope cpp_name_scope with obj_name.

Definition exprtype := type.	(** An expression's non-reference type *)
#[global] Bind Scope cpp_type_scope with exprtype.
Definition decltype := type.	(** Types as used in declarations (≈ ValCat × exprtype) *)
#[global] Bind Scope cpp_type_scope with decltype.
Definition functype := type.	(** Must be [Tfunction] *)
#[global] Bind Scope cpp_type_scope with functype.


Definition integral_type_to_type (v : integral_type.t) : type :=
  Tnum v.(integral_type.size) v.(integral_type.signedness).
Coercion integral_type_to_type : integral_type.t >-> type.

Notation Nenum_const gn id := (Nscoped gn (Nid id)) (only parsing).

Notation function_type := (function_type_ decltype).

(**
In certain places, C++ requires a class name,
for example, for base classes.
In templates, these names do not have to be resolved, e.g. in CRTP.
<<
template<typename T>
struct Foo : T { };
>>
*)
Notation classname := name (only parsing).

(** ** C++ with structured names *)
Notation operator_impl := (operator_impl.t obj_name type).
Notation MethodRef := (MethodRef_ obj_name functype Expr).
Notation Handler := (Handler_ type Expr Stmt).

Module field_name.
  Definition t := atomic_name.
  Definition Id : ident -> t := Nid.
  Definition Anon : _ -> t := Nanon.
  Definition CaptureVar : ident -> t := Nid.
  Definition CaptureThis : t := Nid ".this".
End field_name.
Notation field_name := field_name.t.

(*
#[global] Instance field_name_inh : Inhabited field_name.t.
Proof. rewrite /field_name.t. refine _. Defined.
#[global] Instance field_name_eq_dec : EqDecision field_name.t.
Proof. rewrite /field_name.t. refine _. Defined.
#[global] Hint Opaque field_name.t : typeclass_instances.
*)

(** Keep the scope and the last path component. *)
Fixpoint name_base (n : name) : name :=
  match n with
  | Ninst n _ | Nfunction n _ | Nkeyed n _ => name_base n
  | _ => n
  end.

Notation field := name (only parsing).
Notation Field := Nscoped (only parsing).
Definition f_type (t : field) : globname :=
  match t with
  | Nscoped n _ => n
  | _ => Nunsupported "not a field"
  end.
Definition f_name (t : field) : atomic_name :=
  match t with
  | Nscoped _ n => n
  | _ => Nunsupported_atomic "not a field"
  end.

Definition Ndependent' (t : type) : classname :=
  match t with
  | Tnamed nm => nm
  | Tenum nm => nm
  | _ => Ndependent t
  end.
Lemma Ndependent'_Tnamed x :
  Ndependent' (Tnamed x) = x.
Proof. done. Qed.

Definition Tnamed' (n : name) : type :=
  match n with
  | Ndependent t => t
  | _ => Tnamed n
  end.
Lemma Tnamed'_Ndependent x :
  Tnamed' (Ndependent x) = x.
Proof. done. Qed.


(* Lemma Tnamed_Ndependent' x : *)
(*   Tnamed (Ndependent' x) = x. *)
(* Proof. case: x => //=. try done. Qed. *)

Definition Field'' (t : type) (c : field_name.t) : field :=
  Nscoped (Ndependent' t) c.


(** ** Derived forms *)
Notation Tconst_volatile := (Tqualified QCV).
Notation Tconst := (Tqualified QC).
Notation Tvolatile := (Tqualified QV).
Notation Tmut := (Tqualified QM).
Notation Tmut_volatile := Tvolatile (only parsing).

Notation Tchar := (Tchar_ char_type.Cchar).
Notation Twchar := (Tchar_ char_type.Cwchar).
Notation Tchar8 := (Tchar_ char_type.C8).
Notation Tchar16 := (Tchar_ char_type.C16).
Notation Tchar32 := (Tchar_ char_type.C32).

#[deprecated(since="20240624", note="use [Tschar].")]
Notation Ti8 := (Tnum int_rank.Ichar Signed) (only parsing).
#[deprecated(since="20240624", note="use [Tuchar].")]
Notation Tu8 := (Tnum int_rank.Ichar Unsigned) (only parsing).
#[deprecated(since="20240624", note="use [Tshort].")]
Notation Ti16 := (Tnum int_rank.Ishort Signed) (only parsing).
#[deprecated(since="20240624", note="use [Tushort].")]
Notation Tu16 := (Tnum int_rank.Ishort Unsigned) (only parsing).
#[deprecated(since="20240624", note="use [Tint].")]
Notation Ti32 := (Tnum int_rank.Iint Signed) (only parsing).
#[deprecated(since="20240624", note="use [Tuint].")]
Notation Tu32 := (Tnum int_rank.Iint Unsigned) (only parsing).
#[deprecated(since="20240624", note="use [Tlong] or [Tlonglong].")]
Notation Ti64 := (Tnum int_rank.Ilonglong Signed) (only parsing).
#[deprecated(since="20240624", note="use [Tulong] or [Tulonglong].")]
Notation Tu64 := (Tnum int_rank.Ilonglong Unsigned) (only parsing).
#[deprecated(since="20240624", note="use [Tint128_t].")]
Notation Ti128 := (Tnum int_rank.I128 Signed) (only parsing).
#[deprecated(since="20240624", note="use [Tuint128_t].")]
Notation Tu128 := (Tnum int_rank.I128 Unsigned) (only parsing).

Notation Tschar := (Tnum int_rank.Ichar Signed).
Notation Tuchar := (Tnum int_rank.Ichar Unsigned).

Notation Tushort := (Tnum int_rank.Ishort Unsigned).
Notation Tshort := (Tnum int_rank.Ishort Signed).

Notation Tint := (Tnum int_rank.Iint Signed).
Notation Tuint := (Tnum int_rank.Iint Unsigned).

Notation Tulong := (Tnum int_rank.Ilong Unsigned) (only parsing).
Notation Tlong := (Tnum int_rank.Ilong Signed) (only parsing).

Notation Tulonglong := (Tnum int_rank.Ilonglong Unsigned).
Notation Tlonglong := (Tnum int_rank.Ilonglong Signed).

Notation Tuint128_t := (Tnum int_rank.I128 Unsigned).
Notation Tint128_t := (Tnum int_rank.I128 Signed).

Notation Tfloat16 := (Tfloat_ float_type.Ffloat16).
Notation Tfloat := (Tfloat_ float_type.Ffloat).
Notation Tdouble := (Tfloat_ float_type.Fdouble).
Notation Tlongdouble := (Tfloat_ float_type.Flongdouble).
Notation Tfloat128 := (Tfloat_ float_type.Ffloat128).

Notation Twchar_t := (Tchar_ char_type.Cwchar).
Notation Tchar8_t := (Tchar_ char_type.C8).
Notation Tchar16_t := (Tchar_ char_type.C16).
Notation Tchar32_t := (Tchar_ char_type.C32).

(* NOTE Use [Tbyte] when talking about the offsets for "raw bytes" *)
Notation Tbyte := (Tnum int_rank.Ichar Unsigned) (only parsing).


(** ** Dependent names, types, and terms *)
Fixpoint is_dependentN (n : name) : bool :=
  match n with
  | Ninst n xs => is_dependentN n || existsb is_dependentTA xs
  | Nglobal _ => false
  | Ndependent t => is_dependentT t
  | Nscoped n _ | Nkeyed n _ => is_dependentN n
  | Nfunction n s =>
      (* A template signature binds its numbered parameters. Any enclosing
         template parameters also occur in the scope. *)
      is_dependentN n ||
      (if signature.is_template s then false else signature.existsb is_dependentT s)
  | Nunsupported _ => false
  end

with is_dependentTA (t : temp_arg) : bool :=
  match t with
  | Atype t => is_dependentT t
  | Avalue e => is_dependentE e
  | Apack tas => List.existsb is_dependentTA tas
  | Atemplate nm => is_dependentN nm
  | Atemplate_param _ => true
  | Aunsupported _ => false
  end

with is_dependentT (t : type) : bool :=
  match t with
  | Tparam _
  | Tpack_expansion _
  | Tresult_param _
  | Tresult_global _
  | Tresult_unop _ _
  | Tresult_binop _ _ _
  | Tresult_call _ _
  | Tresult_member_call _ _ _
  | Tresult_parenlist _ _ => true
  | Tresult_member _ _ => true
  | Tauto => true
  | Tptr t
  | Tref t
  | Trv_ref t => is_dependentT t
  | Tnum _ _
  | Tchar_ _
  | Tvoid => false
  | Tarray t _
  | Tincomplete_array t => is_dependentT t
  | Tvariable_array t e => is_dependentT t || is_dependentE e
  | Tnamed n
  | Tenum n => is_dependentN n
  | Tfunction ft => function_type.existsb is_dependentT ft
  | Tbool => false
  | Tmember_pointer gn t => is_dependentT gn || is_dependentT t
  | Tfloat_ _ => false
  | Tqualified _ t => is_dependentT t
  | Trealigned _ t => is_dependentT t
  | Tnullptr
  | Tarch _ _ => false
  | Tdecltype e => is_dependentE e
  | Texprtype e => is_dependentE e
  | Tattributed _ t => is_dependentT t
  | Tunsupported _ => false
  end

with is_dependentE (e : Expr) : bool :=
  match e with
  | Eparam _
  | Eunresolved_global _
  | Eunresolved_sizeof_pack _ _
  | Eunresolved_unop _ _
  | Eunresolved_binop _ _ _
  | Eunresolved_call _ _
  | Eunresolved_member_call _ _ _
  | Eunresolved_parenlist _ _
  | Eunresolved_initlist _ _
  | Eunresolved_member _ _ => true
  | Evar _ t => is_dependentT t
  | Eenum_const n _ => is_dependentN n
  | Eglobal n t => is_dependentN n || is_dependentT t
  | Eglobal_member n t => is_dependentN n || is_dependentT t
  | Echar _ t
  | Estring _ t
  | Eunresolved_string_literal t
  | Eint _ t => is_dependentT t
  | Ebool _
  | Efloat _ _ => false
  | Eunop _ e t => is_dependentE e || is_dependentT t
  | Ebinop _ e1 e2 t => is_dependentE e1 || is_dependentE e2 || is_dependentT t
  | Ederef e t => is_dependentE e || is_dependentT t
  | Eaddrof e => is_dependentE e
  | Eassign e1 e2 t => is_dependentE e1 || is_dependentE e2 || is_dependentT t
  | Eassign_op _ e1 e2 t => is_dependentE e1 || is_dependentE e2 || is_dependentT t
  | Epreinc e t => is_dependentE e || is_dependentT t
  | Epostinc e t => is_dependentE e || is_dependentT t
  | Epredec e t => is_dependentE e || is_dependentT t
  | Epostdec e t => is_dependentE e || is_dependentT t
  | Eseqand e1 e2 => is_dependentE e1 || is_dependentE e2
  | Eseqor e1 e2 => is_dependentE e1 || is_dependentE e2
  | Ecomma e1 e2 => is_dependentE e1 || is_dependentE e2
  | Ecall e es => is_dependentE e || existsb is_dependentE es
  | Eexplicit_cast _ t e => is_dependentE e || is_dependentT t
  | Ecast c e => Cast.existsb is_dependentT c || is_dependentE e
  | Emember _ e _ _ t => is_dependentE e || is_dependentT t
  | Ebitfield _ e _ t => is_dependentE e || is_dependentT t
  | Ebf_glvalue e => is_dependentE e
  | Ebf_andclean e => is_dependentE e
  | Ebf_comma e1 e2 => is_dependentE e1 || is_dependentE e2
  | Ebf_if e1 e2 e3 t => is_dependentE e1 || is_dependentE e2 || is_dependentE e3 || is_dependentT t
  | Ebf_assign e1 e2 t => is_dependentE e1 || is_dependentE e2 || is_dependentT t
  | Ebf_assign_op _ e1 e2 t => is_dependentE e1 || is_dependentE e2 || is_dependentT t
  | Ebf_preinc e t => is_dependentE e || is_dependentT t
  | Ebf_predec e t => is_dependentE e || is_dependentT t
  | Ebf_postinc e t => is_dependentE e || is_dependentT t
  | Ebf_postdec e t => is_dependentE e || is_dependentT t
  | Emember_ignore _ e e' => is_dependentE e || is_dependentE e'
  | Emember_call _ m e es => MethodRef.existsb is_dependentN is_dependentT is_dependentE m || is_dependentE e || existsb is_dependentE es
  | Eoperator_call _ i es => operator_impl.existsb is_dependentN is_dependentT i || existsb is_dependentE es
  | Esubscript e1 e2 t => is_dependentE e1 || is_dependentE e2 || is_dependentT t
  | Esizeof te t
  | Ealignof te t
  | Etypeid te t => sum.existsb is_dependentT is_dependentE te || is_dependentT t
  | Eoffsetof gn _ t => is_dependentT gn || is_dependentT t
  | Econstructor n es t => is_dependentN n || existsb is_dependentE es || is_dependentT t
  | Einherited_constructor n _ t => is_dependentN n || is_dependentT t
  | Elambda n es => is_dependentN n || existsb is_dependentE es
  | Eimplicit e => is_dependentE e
  | Eimplicit_init t => is_dependentT t
  | Eif e1 e2 e3 t => is_dependentE e1 || is_dependentE e2 || is_dependentE e3 || is_dependentT t
  | Eif2 _ e1 e2 e3 e4 t => is_dependentE e1 || is_dependentE e2 || is_dependentE e3 || is_dependentE e4 || is_dependentT t
  | Ethis t => is_dependentT t
  | Enull => false
  | Einitlist es eo t => existsb is_dependentE es || option.existsb is_dependentE eo || is_dependentT t
  | Einitlist_union f oe t => option.existsb is_dependentE oe || is_dependentT t
  | Einitlist_std e t => is_dependentE e || is_dependentT t

  | Enew p es _ t e1 e2 c => is_dependentN p.1 || is_dependentT p.2 || existsb is_dependentE es || is_dependentT t || option.existsb is_dependentE e1 || option.existsb is_dependentE e2 || option.existsb (new_cleanup.existsb is_dependentN is_dependentT) c
  | Edelete _ _ p e t => is_dependentN p || is_dependentE e || is_dependentT t
  | Eandclean e => is_dependentE e
  | Ematerialize_temp e _
  | Eextended_temp e _ _ => is_dependentE e
  | Eatomic _ es t => existsb is_dependentE es || is_dependentT t
  | Estmt s t => is_dependentS s || is_dependentT t
  | Eva_arg e t => is_dependentE e || is_dependentT t
  | Epseudo_destructor _ t e => is_dependentT t || is_dependentE e
  | Earrayloop_init _ e1 _ _ e2 t => is_dependentE e1 || is_dependentE e2 || is_dependentT t
  | Earrayloop_index _ t => is_dependentT t
  | Eopaque_ref _ t => is_dependentT t
  | Ethrow t _ e => is_dependentT t || is_dependentE e
  | Erethrow => false
  | Eunsupported _ t => is_dependentT t
  end

with is_dependentVD (vd : VarDecl) : bool :=
  match vd with
  | Dvar _ t oe => is_dependentT t || option.existsb is_dependentE oe
  | Ddecompose e _ lvd => is_dependentE e || List.existsb is_dependentBD lvd
  | Dinit _ n t oe => is_dependentN n || is_dependentT t || option.existsb is_dependentE oe
  | Dvla_bounds es => List.existsb is_dependentE es
  end

with is_dependentBD (bd : BindingDecl) : bool :=
  match bd with
  | Bvar _ t e
  | Bbind _ t e => is_dependentT t || is_dependentE e
  end

with is_dependentS (s : Stmt) : bool :=
  match s with
  | Sseq ss => List.existsb is_dependentS ss
  | Sdecl ds => List.existsb is_dependentVD ds
  | Sif os ovd e thn els =>
      option.existsb is_dependentS os ||
      option.existsb is_dependentVD ovd || is_dependentE e || is_dependentS thn || is_dependentS els
  | Sif_consteval thn els =>
      is_dependentS thn || is_dependentS els
  | Swhile ovd e b =>
      option.existsb is_dependentVD ovd || is_dependentE e || is_dependentS b
  | Sfor os ovd oe1 oe2 s =>
      option.existsb is_dependentS os || option.existsb is_dependentVD ovd ||
      option.existsb is_dependentE oe1 || option.existsb is_dependentE oe2 || is_dependentS s
  | Sdo b t => is_dependentS b || is_dependentE t
  | Sswitch os ovd e s =>
      option.existsb is_dependentS os ||
      option.existsb is_dependentVD ovd || is_dependentE e || is_dependentS s
  | Scase _
  | Sdefault
  | Sbreak
  | Scontinue => false
  | Sreturn oe => option.existsb is_dependentE oe
  | Sreturn_nrvo _ e => is_dependentE e
  | Sexpr e => is_dependentE e
  | Sattr _ s => is_dependentS s
  | Sasm _ _ ins outs _ =>
      List.existsb (is_dependentE ∘ snd) ins || List.existsb (is_dependentE ∘ snd) outs
  | Slabeled _ s => is_dependentS s
  | Sgoto _ => false
  | Stry _ b hs =>
      is_dependentS b || List.existsb (Handler.existsb is_dependentT is_dependentE is_dependentS) hs
  | Sunsupported _ => false
  end.

(** ** Unsupported names

    An unsupported part can make distinct entities share a name.
    [Nkeyed] identifies the entity even when its name has unsupported parts. *)
Fixpoint atomic_name_has_unsupported (c : atomic_name) : bool :=
  match c with
  | Nstatic _ c => atomic_name_has_unsupported c
  | Nunsupported_atomic _ => true
  | _ => false
  end.

Fixpoint has_unsupportedN (n : name) : bool :=
  match n with
  | Ninst n xs => has_unsupportedN n || existsb has_unsupportedTA xs
  | Nglobal c => atomic_name_has_unsupported c
  | Ndependent t => has_unsupportedT t
  | Nscoped n c => has_unsupportedN n || atomic_name_has_unsupported c
  | Nfunction n s => has_unsupportedN n || signature.existsb has_unsupportedT s
  | Nkeyed _ _ => false
  | Nunsupported _ => true
  end

with has_unsupportedTA (t : temp_arg) : bool :=
  match t with
  | Atype t => has_unsupportedT t
  | Avalue e => has_unsupportedE e
  | Apack tas => List.existsb has_unsupportedTA tas
  | Atemplate nm => has_unsupportedN nm
  | Atemplate_param _ => false
  | Aunsupported _ => true
  end

with has_unsupportedT (t : type) : bool :=
  match t with
  | Tparam _
  | Tpack_expansion _
  | Tresult_param _ => false
  | Tresult_global n => has_unsupportedN n
  | Tresult_unop _ t => has_unsupportedT t
  | Tresult_binop _ t1 t2 => has_unsupportedT t1 || has_unsupportedT t2
  | Tresult_call n ts => has_unsupportedN n || existsb has_unsupportedT ts
  | Tresult_member_call n t ts => has_unsupportedN n || has_unsupportedT t || existsb has_unsupportedT ts
  | Tresult_parenlist t ts => has_unsupportedT t || existsb has_unsupportedT ts
  | Tresult_member t n => has_unsupportedT t || has_unsupportedN n
  | Tauto => false
  | Tptr t
  | Tref t
  | Trv_ref t => has_unsupportedT t
  | Tnum _ _
  | Tchar_ _
  | Tvoid => false
  | Tarray t _
  | Tincomplete_array t => has_unsupportedT t
  | Tvariable_array t e => has_unsupportedT t || has_unsupportedE e
  | Tnamed n
  | Tenum n => has_unsupportedN n
  | Tfunction ft => function_type.existsb has_unsupportedT ft
  | Tbool => false
  | Tmember_pointer gn t => has_unsupportedT gn || has_unsupportedT t
  | Tfloat_ _ => false
  | Tqualified _ t => has_unsupportedT t
  | Trealigned _ t => has_unsupportedT t
  | Tattributed _ t => has_unsupportedT t
  | Tnullptr
  | Tarch _ _ => false
  | Tdecltype e => has_unsupportedE e
  | Texprtype e => has_unsupportedE e
  | Tunsupported _ => true
  end

with has_unsupportedE (e : Expr) : bool :=
  match e with
  | Eparam _ => false
  | Eunresolved_global n => has_unsupportedN n
  | Eunresolved_sizeof_pack _ t => has_unsupportedT t
  | Eunresolved_unop _ e => has_unsupportedE e
  | Eunresolved_binop _ e1 e2 => has_unsupportedE e1 || has_unsupportedE e2
  | Eunresolved_call n es => has_unsupportedN n || existsb has_unsupportedE es
  | Eunresolved_member_call n e es => has_unsupportedN n || has_unsupportedE e || existsb has_unsupportedE es
  | Eunresolved_parenlist ot es
  | Eunresolved_initlist ot es => option.existsb has_unsupportedT ot || existsb has_unsupportedE es
  | Eunresolved_member e n => has_unsupportedE e || has_unsupportedN n
  | Evar _ t => has_unsupportedT t
  | Eenum_const n _ => has_unsupportedN n
  | Eglobal n t => has_unsupportedN n || has_unsupportedT t
  | Eglobal_member n t => has_unsupportedN n || has_unsupportedT t
  | Echar _ t
  | Estring _ t
  | Eunresolved_string_literal t
  | Eint _ t => has_unsupportedT t
  | Ebool _
  | Efloat _ _ => false
  | Eunop op e t => (if op is Uunsupported _ then true else false) || has_unsupportedE e || has_unsupportedT t
  | Ebinop op e1 e2 t => (if op is Bunsupported _ then true else false) || has_unsupportedE e1 || has_unsupportedE e2 || has_unsupportedT t
  | Ederef e t => has_unsupportedE e || has_unsupportedT t
  | Eaddrof e => has_unsupportedE e
  | Eassign e1 e2 t => has_unsupportedE e1 || has_unsupportedE e2 || has_unsupportedT t
  | Eassign_op _ e1 e2 t => has_unsupportedE e1 || has_unsupportedE e2 || has_unsupportedT t
  | Epreinc e t => has_unsupportedE e || has_unsupportedT t
  | Epostinc e t => has_unsupportedE e || has_unsupportedT t
  | Epredec e t => has_unsupportedE e || has_unsupportedT t
  | Epostdec e t => has_unsupportedE e || has_unsupportedT t
  | Eseqand e1 e2 => has_unsupportedE e1 || has_unsupportedE e2
  | Eseqor e1 e2 => has_unsupportedE e1 || has_unsupportedE e2
  | Ecomma e1 e2 => has_unsupportedE e1 || has_unsupportedE e2
  | Ecall e es => has_unsupportedE e || existsb has_unsupportedE es
  | Eexplicit_cast _ t e => has_unsupportedE e || has_unsupportedT t
  | Ecast c e => (if c is Cunsupported _ _ then true else Cast.existsb has_unsupportedT c) || has_unsupportedE e
  | Emember _ e f _ t => has_unsupportedE e || atomic_name_has_unsupported f || has_unsupportedT t
  | Ebitfield _ e _ t => has_unsupportedE e || has_unsupportedT t
  | Ebf_glvalue e => has_unsupportedE e
  | Ebf_andclean e => has_unsupportedE e
  | Ebf_comma e1 e2 => has_unsupportedE e1 || has_unsupportedE e2
  | Ebf_if e1 e2 e3 t => has_unsupportedE e1 || has_unsupportedE e2 || has_unsupportedE e3 || has_unsupportedT t
  | Ebf_assign e1 e2 t => has_unsupportedE e1 || has_unsupportedE e2 || has_unsupportedT t
  | Ebf_assign_op _ e1 e2 t => has_unsupportedE e1 || has_unsupportedE e2 || has_unsupportedT t
  | Ebf_preinc e t => has_unsupportedE e || has_unsupportedT t
  | Ebf_predec e t => has_unsupportedE e || has_unsupportedT t
  | Ebf_postinc e t => has_unsupportedE e || has_unsupportedT t
  | Ebf_postdec e t => has_unsupportedE e || has_unsupportedT t
  | Emember_ignore _ e e' => has_unsupportedE e || has_unsupportedE e'
  | Emember_call _ m e es => MethodRef.existsb has_unsupportedN has_unsupportedT has_unsupportedE m || has_unsupportedE e || existsb has_unsupportedE es
  | Eoperator_call _ i es => operator_impl.existsb has_unsupportedN has_unsupportedT i || existsb has_unsupportedE es
  | Esubscript e1 e2 t => has_unsupportedE e1 || has_unsupportedE e2 || has_unsupportedT t
  | Esizeof te t
  | Ealignof te t
  | Etypeid te t => sum.existsb has_unsupportedT has_unsupportedE te || has_unsupportedT t
  | Eoffsetof gn _ t => has_unsupportedT gn || has_unsupportedT t
  | Econstructor n es t => has_unsupportedN n || existsb has_unsupportedE es || has_unsupportedT t
  | Einherited_constructor n _ t => has_unsupportedN n || has_unsupportedT t
  | Elambda n es => has_unsupportedN n || existsb has_unsupportedE es
  | Eimplicit e => has_unsupportedE e
  | Eimplicit_init t => has_unsupportedT t
  | Eif e1 e2 e3 t => has_unsupportedE e1 || has_unsupportedE e2 || has_unsupportedE e3 || has_unsupportedT t
  | Eif2 _ e1 e2 e3 e4 t => has_unsupportedE e1 || has_unsupportedE e2 || has_unsupportedE e3 || has_unsupportedE e4 || has_unsupportedT t
  | Ethis t => has_unsupportedT t
  | Enull => false
  | Einitlist es eo t => existsb has_unsupportedE es || option.existsb has_unsupportedE eo || has_unsupportedT t
  | Einitlist_union f oe t => option.existsb has_unsupportedE oe || has_unsupportedT t
  | Einitlist_std e t => has_unsupportedE e || has_unsupportedT t

  | Enew p es _ t e1 e2 c => has_unsupportedN p.1 || has_unsupportedT p.2 || existsb has_unsupportedE es || has_unsupportedT t || option.existsb has_unsupportedE e1 || option.existsb has_unsupportedE e2 || option.existsb (new_cleanup.existsb has_unsupportedN has_unsupportedT) c
  | Edelete _ _ p e t => has_unsupportedN p || has_unsupportedE e || has_unsupportedT t
  | Eandclean e => has_unsupportedE e
  | Ematerialize_temp e _
  | Eextended_temp e _ _ => has_unsupportedE e
  | Eatomic _ es t => existsb has_unsupportedE es || has_unsupportedT t
  | Estmt s t => has_unsupportedS s || has_unsupportedT t
  | Eva_arg e t => has_unsupportedE e || has_unsupportedT t
  | Epseudo_destructor _ t e => has_unsupportedT t || has_unsupportedE e
  | Earrayloop_init _ e1 _ _ e2 t => has_unsupportedE e1 || has_unsupportedE e2 || has_unsupportedT t
  | Earrayloop_index _ t => has_unsupportedT t
  | Eopaque_ref _ t => has_unsupportedT t
  | Ethrow t _ e => has_unsupportedT t || has_unsupportedE e
  | Erethrow => false
  | Eunsupported _ _ => true
  end

with has_unsupportedVD (vd : VarDecl) : bool :=
  match vd with
  | Dvar _ t oe => has_unsupportedT t || option.existsb has_unsupportedE oe
  | Ddecompose e _ lvd => has_unsupportedE e || List.existsb has_unsupportedBD lvd
  | Dinit _ n t oe => has_unsupportedN n || has_unsupportedT t || option.existsb has_unsupportedE oe
  | Dvla_bounds es => List.existsb has_unsupportedE es
  end

with has_unsupportedBD (bd : BindingDecl) : bool :=
  match bd with
  | Bvar _ t e
  | Bbind _ t e => has_unsupportedT t || has_unsupportedE e
  end

with has_unsupportedS (s : Stmt) : bool :=
  match s with
  | Sseq ss => List.existsb has_unsupportedS ss
  | Sdecl ds => List.existsb has_unsupportedVD ds
  | Sif os ovd e thn els =>
      option.existsb has_unsupportedS os ||
      option.existsb has_unsupportedVD ovd || has_unsupportedE e || has_unsupportedS thn || has_unsupportedS els
  | Sif_consteval thn els =>
      has_unsupportedS thn || has_unsupportedS els
  | Swhile ovd e b =>
      option.existsb has_unsupportedVD ovd || has_unsupportedE e || has_unsupportedS b
  | Sfor os ovd oe1 oe2 s =>
      option.existsb has_unsupportedS os || option.existsb has_unsupportedVD ovd ||
      option.existsb has_unsupportedE oe1 || option.existsb has_unsupportedE oe2 || has_unsupportedS s
  | Sdo b t => has_unsupportedS b || has_unsupportedE t
  | Sswitch os ovd e s =>
      option.existsb has_unsupportedS os ||
      option.existsb has_unsupportedVD ovd || has_unsupportedE e || has_unsupportedS s
  | Scase _
  | Sdefault
  | Sbreak
  | Scontinue => false
  | Sreturn oe => option.existsb has_unsupportedE oe
  | Sreturn_nrvo _ e => has_unsupportedE e
  | Sexpr e => has_unsupportedE e
  | Sattr _ s => has_unsupportedS s
  | Sasm _ _ ins outs _ =>
      List.existsb (has_unsupportedE ∘ snd) ins || List.existsb (has_unsupportedE ∘ snd) outs
  | Slabeled _ s => has_unsupportedS s
  | Sgoto _ => false
  | Stry _ b hs =>
      has_unsupportedS b || List.existsb (Handler.existsb has_unsupportedT has_unsupportedE has_unsupportedS) hs
  | Sunsupported _ => true
  end.
