(*
 * Copyright (c) 2023-2025 BlueRock Security, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)

Require Import skylabs.lang.cpp.syntax.prelude.
Require Import skylabs.lang.cpp.syntax.core.
Require Import skylabs.lang.cpp.syntax.types.
Require Import skylabs.lang.cpp.syntax.typing.
Require Import skylabs.lang.cpp.syntax.stmt.
Require Import skylabs.lang.cpp.syntax.namemap.
Require Import skylabs.lang.cpp.syntax.translation_unit.
Require Import skylabs.lang.cpp.syntax.abi.
Require Import skylabs.lang.cpp.syntax.name_notation.
Import UPoly.

#[local] Open Scope monad_scope.

(* TODO: a little "sloppy" with the errors *)
mlock Definition breadcrumb {t : Set} (_ : t) : Error.t := inhabitant.
mlock Definition Bad_allocation_function_args (_ : list type) : Error.t := inhabitant.
mlock Definition Can_initialize (dt it : decltype) : Error.t := inhabitant.

(** ** <<std::initializer_list>>

The class from <https://eel.is/c++draft/dcl.init.list#5>. The name is fixed by
the standard and is never versioned.

NOTE [std_initializer_list] and [Tstd_initializer_list] must be [Abbreviation]s,
not hidden behind [Definition]s, since ASTs will expand them.
*)
Abbreviation std_initializer_list := "std::initializer_list"%cpp_name (only parsing).

(** <<std::initializer_list<ety> >>. *)
Abbreviation Tstd_initializer_list ety :=
  (Tnamed (Ninst std_initializer_list [Atype ety])) (only parsing).

(**
[std_initializer_list_element cls] is the <<E>> of <<std::initializer_list<E> >>,
when [cls] is that class.

NOTE <<E>> is read off the *class*. [dcl.init.list#5] then fixes the backing
array to <<const E[N]>>, so recovering <<E>> from the array instead -- by erasing
qualifiers, say -- would conflate the <<const>> that [dcl.init.list#5] adds with
one that is genuinely part of <<E>>, and so get
<<std::initializer_list<const int> >> wrong.
*)
Definition std_initializer_list_element (cls : name) : option type :=
  match cls with
  | Ninst hd [Atype ety] =>
      if bool_decide (hd = std_initializer_list) then Some ety else None
  | _ => None
  end.

Succeed Example TEST_std_initializer_list_element :
  std_initializer_list_element (Ninst std_initializer_list [Atype Tint])
    = Some Tint := eq_refl.

(** The <<const E>> case, which a qualifier-erasing version gets wrong. *)
Succeed Example TEST_std_initializer_list_element_const :
  std_initializer_list_element (Ninst std_initializer_list [Atype (Tconst Tint)])
    = Some (Tconst Tint) := eq_refl.

(** Not <<std::initializer_list>>. *)
Succeed Example TEST_std_initializer_list_element_other :
  std_initializer_list_element (Nglobal (Nid "my_span")) = None := eq_refl.

(** Not an instantiation at all. *)
Succeed Example TEST_std_initializer_list_element_uninst :
  std_initializer_list_element std_initializer_list = None := eq_refl.

(** The types at which a call can name <<__builtin_operator_new>> or
<<__builtin_operator_delete>>. cpp2v prints the type of the function that
overload resolution selects, but the unit declares each builtin only once. The
list follows Clang ([FunctionDecl::isUsableAsGlobalAllocationFunctionInConstantEvaluation]),
without the type-aware forms of C++26. *)
Definition builtin_allocation_types (size_t : type) (n : name) : list type :=
  let align : type := "enum std::align_val_t"%cpp_type in
  let nothrow : type := "const std::nothrow_t&"%cpp_type in
  let unsized :=
    e ← [[]; [align]; [nothrow]; [align; nothrow]];
    [e; e ++ [Tenum "__hot_cold_t"]] in
  if bool_decide (n = "__builtin_operator_new"%cpp_name) then
    (fun e => Tfunction (FunctionType (Tptr Tvoid) (size_t :: e))) <$> unsized
  else if bool_decide (n = "__builtin_operator_delete"%cpp_name) then
    (fun e => Tfunction (FunctionType Tvoid (Tptr Tvoid :: e))) <$>
      (unsized ++ [[size_t]; [size_t; align]])
  else [].

Module decltype.

  (**
  [to_exprtype] decomposes a declaration type into a value category
  and expression type. This is delicate because xvalue references to
  function types induce lvalue expressions.

  [to_valcat] is similar, but keeps only the value category. Matching
  on [to_valcat t] is simpler than matching on [t] when [t] might be
  an xvalue reference to a function type.
  *)
  Definition to_exprtype (t : decltype) : ValCat * exprtype :=
    match drop_qualifiers t with
    | Tref u => (Lvalue, u)
    | Trv_ref u =>
      match drop_qualifiers u with
      | Tfunction _ as f =>
        (**
        Both "a function call or an overloaded operator expression,
        whose return type is rvalue reference to function" and "a cast
        expression to rvalue reference to function type" are lvalue
        expressions.

        This also applies to <<__builtin_va_arg>> (an extension).

        https://en.cppreference.com/w/cpp/language/value_category#lvalue
        https://www.eel.is/c++draft/expr.call#13
        https://www.eel.is/c++draft/expr.static.cast#1
        https://www.eel.is/c++draft/expr.reinterpret.cast#1
        https://www.eel.is/c++draft/expr.cast#1 (C-style casts)

        NOTE: We return the function type without qualifiers in light
        of "A function or reference type is always cv-unqualified."
        <https://www.eel.is/c++draft/basic.type.qualifier#1>
        *)
        (Lvalue, f)
      | _ => (Xvalue, u)
      end
    | _ => (Prvalue, t)	(** Promote sharing, rather than normalize qualifiers *)
    end.
  Definition to_valcat (t : decltype) : ValCat := (to_exprtype t).1.

  (**
  Compute a declaration type from a value category and expression
  type.

  Up to dropping qualifiers on reference and function types, this is
  intended to be a partial inverse of [to_exprtype].
  *)
  Definition of_exprtype (vc : ValCat) (t : exprtype) : decltype :=
    (**
    As [t : Mexprtype], we do not need [tref], [trv_ref].
    *)
    match vc with
    | Lvalue => Tref t
    | Xvalue => Trv_ref t
    | Prvalue => t
    end.

  Module internal.
  Section with_lang.
    Record ext_tu : Set :=
    { ext_symbols : name -> option decltype
    ; ext_types : name -> option GlobDecl
    ; ext_abi : abi.t
    ; ext_dropped : name -> bool
      (** the symbols that [cpp.prog] dropped ([dropped_symbols]) *) }.

    #[local] Definition M : Set -> Type :=
      readerT.M (ext_tu * decltype * option exprtype * list (localname * decltype)) (trace.M Error.t).
    #[local] Instance M_Ret : MRet M := _.
    #[local] Instance M_Ap : Ap M := _.
    #[local] Instance M_Bind : MBind M := _.
    #[local] Instance M_Fail : MFail M := _.
    #[local] Instance M_Throw : Trace Error.t M := _.
    #[local] Hint Opaque M : typeclass_instances.

    Definition trace {T : Set} {U} (v : T) (m : M U) : M U :=
      trace (breadcrumb v) m.
    Definition throw {T : Set} {U} (v : T) : M U :=
      trace v mfail.

    Definition type_of_global (n : name) : M decltype :=
      let* osym := readerT.asks (fun '(tu, _, _, _) => tu.(ext_symbols) n) in
      match osym with
      | Some sym => mret sym
      | None => throw ("failed to find global "%bs, n)
      end.

    Definition global (n : name) : M GlobDecl :=
      let* osym := readerT.asks (fun '(tu, _, _, _) => tu.(ext_types) n) in
      match osym with
      | Some gd => mret gd
      | None => throw ("failed to find global "%bs, n)
      end.

    Fixpoint map2 {T U V : Set} (f : T -> U -> M V) (ts : list T) (us : list U) : M (list V) :=
      match ts , us with
      | nil , nil => mret nil
      | t :: ts , u :: us => cons <$> f t u <*> map2 f ts us
      | _ , _ => throw ("lists with different lengths "%pstring, ts, us)
      end.

    (** Returns the class name *)
    Definition is_constructor (n : name) : M name :=
      (* TODO: this should be replaced by something that actually knows about the kind.
         Lift the definition of <<okind>> here.
       *)
      match n with
      | Nscoped n (Nctor _) => mret n
      | Ninst (Nscoped n (Nctor _)) ts => mret n
      | _ => throw ("not a constructor "%pstring, n)
      end.

    Definition type_of_constant (n : name) (id : ident) : M decltype :=
      let* osym := readerT.asks (fun '(tu, _, _, _) => tu.(ext_types) $ Nscoped n (Nid id)) in
      match osym with
      | Some (Gconstant ty _) => mret ty
      | Some ty => throw ("global symbol "%bs, Nscoped n (Nid id), " was not a constant "%bs, ty)
      | None => throw ("failed to find global "%bs, Nscoped n (Nid id))
      end.

    Definition ask_return : M decltype :=
      readerT.asks (fun '(_, a,_,_) => a).
    (** The type [size_t] of the ABI of the translation unit. *)
    Definition ask_size_t : M decltype :=
      readerT.asks (fun '(tu, _, _, _) => abi.size_t_type tu.(ext_abi)).
    Definition ask_this : M exprtype :=
      let* rt := readerT.asks (fun '(_,this,_) => this) in
      match rt with
      | None => mfail
      | Some ty => mret ty
      end.
    Definition of_option {T : Set} (o : option T) : M T :=
      match o with
      | None => mfail
      | Some v => mret v
      end.

    (* Bindings *)
    Record bindings : Set := { _bindings : list (localname * decltype) }.
    Instance bindings_empty : Empty bindings := {| _bindings := nil |}.
    Definition with_var {T} (x : localname) (t : decltype) : M T -> M T :=
      readerT.local (fun '(ret, this, vars) => (ret, this, (x,t) :: vars)).
    Definition with_bindings {T} (b : bindings) (m : M T) : M T :=
      fold_right (fun xt => with_var xt.1 xt.2) m b.(_bindings).
    #[local] Instance bindings_monoid : monoid.Monoid bindings :=
      {| monoid.monoid_unit := bindings_empty
       ; monoid.monoid_op a b := {| _bindings := a.(_bindings) ++ b.(_bindings) |} |}.

    Definition var_type (n : localname) : M decltype :=
      let* vars := readerT.asks (fun '(_,_,vars) => vars) in
      match List.find (fun x => bool_decide (x.1 = n)) vars with
      | None => throw ("failed to find variable "%bs, n, " in "%bs, vars)
      | Some t => mret t.2
      end.

    (**
    The declaration type of an explicit cast to type [t] or a call to
    a function or overloaded operator returning type [t] or a
    [__builtin_va_arg] of type [t].
    *)
    Definition normalize (t : decltype) : decltype :=
      let p := to_exprtype t in
      of_exprtype p.1 p.2.

    (** The type of a call or a cast that initially has the type [t] (see also
        [normalize]). A prvalue has cv-qualifiers only if its type is a class or
        array type (https://www.eel.is/c++draft/expr.type#2). For example, a
        call of a function that returns <<const int>> has the type <<int>>. The
        types of <typing.v> do not have this adjustment. *)
    Definition adjust_prvalue (t : decltype) : decltype :=
      qual_norm (fun cv t =>
        match unrealign_head t with
        | Tnamed _
        | Tarray _ _
        | Tincomplete_array _
        | Tvariable_array _ _ => tqualified cv t
        | _ => t
        end) (normalize t).

    (** Function return type *)
    Definition from_function_type (ft : function_type) : decltype :=
      normalize ft.(ft_return).
    Definition from_functype (t : functype) : M decltype :=
      match t with
      | Tfunction ft => mret $ from_function_type ft
      | _ => mfail
      end.
    Definition require_functype (t : decltype) : M function_type :=
      match t with
      | Tfunction ft => mret ft
      | _ => mfail
      end.
    Definition require_mfunctype (t : decltype) : M (decltype * function_type) :=
      match t with
      | Tmember_pointer nm ft => pair nm <$> require_functype ft
      | _ => mfail
      end.

    (** The value of the last statement of a statement expression ([Estmt]). An
        expression statement has a value, also with labels or attributes. All
        other statements have no value, for example a nested block, also if it
        ends with an expression. *)
    Variant stmt_value : Set :=
    | Vnone
    | Vtype (t : decltype) (** a value of type [t] *)
    | Vtype_or_none (t : decltype)
      (** The block ends with an expression statement and then [Sskip], which
          cpp2v prints for <<;>> and for <<{}>>. With <<({ 1; {} })>>, there is
          no value. With <<({ 1; ; })>>, there is no value in Clang 22, but
          earlier versions of Clang ignore the last <<;>>. *)
    | Vunsupported (** cpp2v did not print the statement ([Sunsupported]) *).

    Section fixpoint.
      Context (of_expr : Expr -> M decltype).
      Context (of_stmt : Stmt -> M stmt_value).

      Definition of_unop (op : UnOp) (t : exprtype) : M decltype :=
        match op with
        | Uplus =>
          (* also for pointers (https://www.eel.is/c++draft/expr.unary.op#7) *)
          if t is Tptr _ then mret t
          else if is_arithmetic t then mret t else mfail
        | Uminus =>
          if is_arithmetic t then mret t else mfail (* TODO: check this *)
        | Unot => if is_arithmetic t then mret Tbool else mfail
        | Ubnot => if is_arithmetic t then mret t else mfail
        | Uunsupported _ => mfail
        end.

      Definition of_binop (op : BinOp) (l r : decltype) (t : exprtype) : M decltype :=
        match op with
        | Bdotp =>
          (**
          The value category of [e1.*e2] is (i) that of [e1] (xvalue
          or lvalue) when [e2] points to a field and (ii) prvalue when
          [e2] points to a method.

          We need only address (i) here because when [e2] is a method,
          the result of [e1.*e2] must be immediately applied, and
          cpp2v emits [Emember_call] rather than [Ebinop] for indirect
          method calls.

          https://www.eel.is/c++draft/expr.mptr.oper#6
          *)
          match l with
          | Trv_ref _ => mret $ Trv_ref t
          | _ => mret $ Tref t
          end
        | Bdotip => mret $ Tref t	(* derived from [Bdotp] *)
        | _ => mret t
        end.

      Definition of_member (Et : bool * exprtype) (mut : bool) (t : decltype) : M decltype :=
        let '(ref, et) := to_exprtype t in
        match ref with
        | Lvalue | Xvalue => mret $ Tref et
        | Prvalue =>
          let oty := Et.2 in
          let qual :=
            let '(ocv, _) := decompose_type oty in
            CV (if mut then false else q_const ocv) (q_volatile ocv)
          in
          let ty := tqualified qual et in
          if Et.1 then mret $ Trv_ref ty else mret $ Tref ty
        end.

      Definition of_subscript (t1 t2 : decltype) (t : exprtype) : M decltype :=
        (* we need to handle arrays and pointers.
           Arrays can be lvalues or xvalues. An aligned typedef of an array
           type gives an array object a [Trealigned] type.
         *)
        let arithmetic t := guard (Is_true $ is_arithmetic t) in
        let array_type t := array_type (unrealign_head t) in
        match drop_qualifiers t1 , drop_qualifiers t2 with
        | Tref aty , other => const (tref QM) <$> arithmetic other <*> of_option (array_type aty)
        | Trv_ref aty , other => const (trv_ref QM) <$> arithmetic other <*> of_option (array_type aty)
        | Tptr ety , other => const (Tref ety) <$> arithmetic other
        | other , Tref aty => const (tref QM) <$> arithmetic other <*> of_option (array_type aty)
        | other , Trv_ref aty => const (trv_ref QM) <$> arithmetic other <*> of_option (array_type aty)
        | other , Tptr ety => const (Tref ety) <$> arithmetic other
        | _ , _ => mfail
        end.

      (** In a template, an expression can have a type and a value category that
          are not known before the instantiation. *)
      Definition is_unknown (t : decltype) : bool :=
        match t with
        | Tresult_param _ | Tresult_global _ | Tresult_unop _ _ | Tresult_binop _ _ _
        | Tresult_call _ _ | Tresult_member_call _ _ _ | Tresult_parenlist _ _
        | Tresult_member _ _ | Tauto | Tdecltype _ | Texprtype _ => true
        | _ => false
        end.

      Definition requireL (t : decltype) : M exprtype :=
        match t with
        | Tref t => mret t
        | _ => if is_unknown t then mret t else mfail
        end.
      Definition requireGL_get (t : decltype) : M (bool * exprtype) :=
        match t with
        | Tref t => mret (false, t)
        | Trv_ref t => mret (true, t)
        | _ => if is_unknown t then mret (false, t) else mfail
        end.
      Definition requireGL (t : decltype) : M exprtype :=
        snd <$> requireGL_get t.
      Definition requirePR (t : decltype) : M exprtype :=
        match t with
        | Tref _ | Trv_ref _ => mfail
        | _ => mret t
        end.
      Definition requireR (t : decltype) : M exprtype :=
        match t with
        | Tref _ => mfail
        | _ => mret t
        end.
      Definition require_eq {T : Set} {_ : EqDecision T} (l : T) (r : T) : M unit :=
        trace ("require equal "%bs, l, " = "%bs, r) $
        const () <$> guard (l = r).

      (** An array type has the cv-qualifiers of its elements
          (https://www.eel.is/c++draft/basic.type.qualifier#3). Thus, with
          <<typedef int B[2];>>, [Tconst (Tarray Tint 2)] and
          [Tarray (Tconst Tint) 2] are the same type, <<const B>>. An AST has
          both forms: cpp2v prints the first one for a use of <<const B>>, and
          [normalize_type] changes it to the second one in each function
          type. *)
      Definition same_type (t u : type) : Prop :=
        normalize_type t = normalize_type u.
      #[local] Instance same_type_dec t u : Decision (same_type t u) :=
        decide (normalize_type t = normalize_type u).

      Definition require_same_type (t u : type) : M unit :=
        trace ("require same type "%bs, t, " = "%bs, u) $
        const () <$> guard (same_type t u).

      (** The cv-qualifiers of a type and the type without them, like
          [decompose_type], but the elements of an array type also give and
          lose their cv-qualifiers (see [same_type]). *)
      Fixpoint split_qualifiers (t : type) : type_qualifiers * type :=
        match t with
        | Tqualified q t => let p := split_qualifiers t in (merge_tq q p.1, p.2)
        | Trealigned n t => let p := split_qualifiers t in (p.1, Trealigned n p.2)
        | Tarray t n => let p := split_qualifiers t in (p.1, Tarray p.2 n)
        | Tincomplete_array t =>
            let p := split_qualifiers t in (p.1, Tincomplete_array p.2)
        | Tvariable_array t e =>
            let p := split_qualifiers t in (p.1, Tvariable_array p.2 e)
        | _ => (QM, t)
        end.

      (** [unless_dependent ts m]: the check [m], if no type of [ts] is
          dependent. The AST of a template does not have the implicit
          conversions to a dependent type, and of an expression that is
          type-dependent, since Clang adds them in the instantiation. *)
      Definition unless_dependent (ts : list type) (m : M unit) : M unit :=
        if List.existsb is_dependentT ts then mret () else m.

      (** Whether Clang treats [e] as type-dependent
          (https://www.eel.is/c++draft/temp.dep.expr). The type of a
          type-dependent expression can be known, for example of <<this->i>>,
          where [i] is a member of a base class that is not dependent. On the
          other hand, <<sizeof(T)>> is not type-dependent. *)
      Fixpoint is_type_dependent (e : Expr) : bool :=
        match e with
        | Eparam _ | Eunresolved_global _ | Eunresolved_unop _ _
        | Eunresolved_binop _ _ _ | Eunresolved_call _ _
        | Eunresolved_member_call _ _ _ | Eunresolved_member _ _ => true
        | Eunresolved_parenlist ot _ | Eunresolved_initlist ot _ =>
            from_option is_dependentT true ot
        | Eunresolved_sizeof_pack _ _ | Esizeof _ _ | Ealignof _ _ | Etypeid _ _
        | Eoffsetof _ _ _ | Edelete _ _ _ _ _ | Epseudo_destructor _ _ _
        | Ebool _ | Efloat _ _ | Enull | Ethrow _ _ _ | Erethrow => false
        | Eunop _ e t | Ederef e t | Epreinc e t | Epredec e t | Epostinc e t
        | Epostdec e t | Ebf_preinc e t | Ebf_predec e t | Ebf_postinc e t
        | Ebf_postdec e t | Emember _ e _ _ t | Ebitfield _ e _ t =>
            is_type_dependent e || is_dependentT t
        | Eaddrof e | Eimplicit e | Eandclean e | Ebf_andclean e | Ebf_glvalue e
        | Ematerialize_temp e _ | Emember_ignore _ _ e => is_type_dependent e
        | Ebinop _ e1 e2 t | Eassign e1 e2 t | Eassign_op _ e1 e2 t
        | Ebf_assign e1 e2 t | Ebf_assign_op _ e1 e2 t | Esubscript e1 e2 t =>
            is_type_dependent e1 || is_type_dependent e2 || is_dependentT t
        | Eif _ e1 e2 t | Ebf_if _ e1 e2 t | Eif2 _ _ _ e1 e2 t =>
            is_type_dependent e1 || is_type_dependent e2 || is_dependentT t
        | Eseqand e1 e2 | Eseqor e1 e2 | Ecomma e1 e2 | Ebf_comma e1 e2 =>
            is_type_dependent e1 || is_type_dependent e2
        | Ecall e es => is_type_dependent e || List.existsb is_type_dependent es
        | Ecast c e' =>
            match c with
            | Cl2r | Cl2r_bitfield | Carray2ptr | Cfun2ptr | Cuser =>
                is_type_dependent e'
            | _ => from_option is_dependentT false (decltype.of_expr e)
            end
        | _ => from_option is_dependentT false (decltype.of_expr e)
        end.

      (** [or_dependent es strict lenient]: the check [strict] of the operands
          [es]. If one of them is type-dependent, no operand has its implicit
          conversions in the AST, for example the operand [i] of <<p += i>> with
          <<T *p>>. Then the check [lenient] is sufficient. *)
      Definition or_dependent (es : list Expr) (strict lenient : M unit) : M unit :=
        readerT.mk $ fun s =>
          match readerT.run strict s with
          | trace.Success x => trace.Success x
          | r => if List.existsb is_type_dependent es then readerT.run lenient s else r
          end.

      (** The type of an operand after the lvalue-to-rvalue, array-to-pointer and
          function-to-pointer conversions. *)
      Definition decay (t : decltype) : decltype :=
        let p := to_exprtype t in
        match p.1 with
        | Prvalue => t
        | _ =>
            let q := split_qualifiers p.2 in
            match unrealign_head q.2 with
            | Tarray t _ | Tincomplete_array t | Tvariable_array t _ =>
                Tptr (tqualified q.1 t)
            | Tfunction _ as t => Tptr t
            | t => t
            end
        end.

      (** A type that cannot be a class or an enumeration in an instantiation.
          Thus an operator with operands of these types is not overloaded. *)
      Definition is_builtin (t : decltype) : bool :=
        match unrealign_head (drop_qualifiers (to_exprtype t).2) with
        | Tptr _ | Tnum _ _ | Tchar_ _ | Tbool | Tfloat_ _ | Tnullptr | Tvoid
        | Tmember_pointer _ _ | Tarray _ _ | Tincomplete_array _
        | Tvariable_array _ _ | Tfunction _ => true
        | _ => false
        end.
      Definition if_builtin (ts : list decltype) (m : M unit) : M unit :=
        if List.forallb is_builtin ts then m else mret ().

      (* determine if this type can be used in an <<if>> *)
      Definition testable (t : exprtype) : M unit :=
        match t with
        | Tnum _ _
        | Tptr _
        | Tbool
        | Tnullptr
        | Tchar_ _
        | Tfloat_ _ => mret ()
        | _ => mfail
        end.
      (** the same without the implicit conversions *)
      Definition dependent_testable (t : decltype) : M unit :=
        let t := decay t in
        if t is Tmember_pointer _ _ then mret () else
        if_builtin [t] $ testable t.
      Definition require_testable (e : Expr) (t : decltype) : M unit :=
        or_dependent [e] (testable t) $ dependent_testable t.

      (** Determine if a prvalue of this type can be the condition of a
          <<switch>>: an integral or enumeration type after the integral
          promotions (https://www.eel.is/c++draft/stmt.switch#2). The
          promotions change <<bool>>, the character types, the types with a
          lower rank than <<int>>, and the unscoped enumerations. A [Tenum] is
          thus a scoped enumeration, but the AST does not have this
          information. *)
      Definition require_switchable (e : Expr) (t : decltype) : M unit :=
        trace ("condition of a switch"%bs, t) $
        or_dependent [e]
          match t with
          | Tnum (int_rank.Ichar | int_rank.Ishort) _ => mfail
          | Tnum _ _
          | Tenum _ => mret ()
          | _ => mfail
          end $
          (* without the integral promotions *)
          let t := decay t in
          if_builtin [t]
            match t with
            | Tnum _ _ | Tchar_ _ | Tbool => mret ()
            | _ => mfail
            end.

      Definition require_ptr (t : decltype) : M exprtype :=
        match t with
        | Tptr t => mret t
        | _ => if is_unknown t then mret Tauto else mfail
        end.

      Definition arrow_deref (arrow : bool) : decltype -> M exprtype :=
        if arrow then require_ptr else requireGL.
      Definition arrow_deref_get (arrow : bool) : decltype -> M (bool * exprtype) :=
        if arrow then fun t => pair false <$> require_ptr t else requireGL_get.

      Notation "a >=> b" := (a >>= b) (at level 61, left associativity).

      (* TODO upstream *)
      Definition is_volatile (t : exprtype) : bool :=
        qual_norm (fun cv _ => q_volatile cv) t.

      Succeed Example _0 : bool_decide (tq_le QM QC) := I.
      (* END upstream *)

      (** [Trealigned] at the head of a type only states the alignment of
          an object, not its values ([has_type_realigned]): a value of type
          [t] initializes an object of type [Trealigned n t], and a
          variable may be named at a type that differs only so. A pointer
          whose pointee differs by its alignment needs a conversion, which
          cpp2v prints as [Cnoop] (with no Clang node for it), since the
          pointer types have different values ([has_type]). *)
      Definition same_but_alignment (dt t : type) : Prop :=
        same_type (unrealign_head dt) (unrealign_head t).
      #[local] Instance same_but_alignment_dec dt t :
        Decision (same_but_alignment dt t).
      Proof. rewrite /same_but_alignment. apply _. Defined.

      Definition can_initialize (dt : decltype) (t : decltype) : M unit :=
        let ref_conv dt t :=
          let '(dq, dt) := split_qualifiers dt in
          let '(q, t) := split_qualifiers t in
          let* _ := guard (tq_le q dq) in
          let* _ := guard (same_type dt t) in
          mret ()
        in
        let ptr_conv dt t :=
          let '(dq, dt) := split_qualifiers dt in
          let '(q, t) := split_qualifiers t in
          let* _ := guard (tq_le q dq) in
          let* _ := guard (same_type dt t \/ dt = Tvoid) in
          mret ()
        in
        trace (Can_initialize dt t) $
          unless_dependent [dt; t] $
          match (split_qualifiers dt).2 , (split_qualifiers t).2 with
          | Tref dt , Tref t
          | Trv_ref dt , Trv_ref t =>
              ref_conv dt t
          | Tref dt , Trv_ref t =>
              (* A reference to <<const volatile>> does not bind to an xvalue
                 (https://www.eel.is/c++draft/dcl.init.ref#5.2). *)
              if bool_decide ((split_qualifiers dt).1 = QC)
              then ref_conv dt t
              else mfail
          | Tptr dt , Tptr t =>
              ptr_conv dt t
          | dt , t =>
              let* _ := guard (same_but_alignment dt t) in mret ()
          end.

      (** No instantiation has an implicit conversion of [e], which has the type
          [t], to the type [dt]: between pointers and numbers, except for the
          literal <<0>> (https://www.eel.is/c++draft/conv.ptr#1). *)
      Definition never_converts (dt : decltype) (e : Expr) (t : decltype) : bool :=
        match unrealign_head (drop_qualifiers dt) ,
              unrealign_head (drop_qualifiers (decay t)) with
        | Tptr _ , (Tnum _ _ | Tchar_ _ | Tbool | Tfloat_ _) =>
            if e is Eint 0 _ then false else true
        | (Tnum _ _ | Tchar_ _ | Tfloat_ _) , Tptr _ => true
        | _ , _ => false
        end.

      (** [e] has the type [t] and initializes an object or a reference of the
          type [dt]. *)
      Definition initialize (dt : decltype) (e : Expr) (t : decltype) : M unit :=
        or_dependent [e] (can_initialize dt t) $ mret () ;;
        trace (Can_initialize dt t) $
          const () <$> guard (Is_true $ negb $ never_converts dt e t).

      Fixpoint check_args (ar : function_arity) (ts : list decltype) (tes : list decltype) : M unit :=
        match ts , tes with
        | nil , nil => mret ()
        | t :: ts , te :: tes =>
            (* toplevel qualifiers on arguments are ignored *)
            let* _ := can_initialize t te in
            check_args ar ts tes
        | nil , te :: tes =>
            match ar with
            | Ar_Variadic => mret () (* TODO: should check that all arguments can be passed as variadic arguments *)
            | _ => mfail
            end
        | _ , _ => mfail
        end.

      (** [t] without its qualifiers, and without the alignments and attributes
          of typedefs. Equal types of C++ can have different representations of
          these. *)
      Fixpoint erase_sugar (t : type) : type :=
        match t with
        | Tqualified _ t | Trealigned _ t | Tattributed _ t => erase_sugar t
        | Tptr t => Tptr (erase_sugar t)
        | Tref t => Tref (erase_sugar t)
        | Trv_ref t => Trv_ref (erase_sugar t)
        | Tarray t n => Tarray (erase_sugar t) n
        | Tincomplete_array t => Tincomplete_array (erase_sugar t)
        | Tvariable_array t e => Tvariable_array (erase_sugar t) e
        | Tmember_pointer cls t => Tmember_pointer (erase_sugar cls) (erase_sugar t)
        | Tfunction ft =>
            Tfunction $ FunctionType (ft_cc:=ft.(ft_cc)) (ft_arity:=ft.(ft_arity))
              (erase_sugar ft.(ft_return)) (List.map erase_sugar ft.(ft_params))
        | _ => t
        end.

      (** The type [ft] of the deallocation function of a new-expression. The
          function takes the pointer, [implicits] implicit arguments, and the
          placement arguments. The allocation function has [placement]
          parameters for them, and an ellipsis if [variadic]. The deallocation
          function has the same ones (<https://eel.is/c++draft/expr.new#30>).
          This compares only the number of the parameters: equal types can have
          different representations here, for example with a typedef that has an
          alignment or an attribute. *)
      Definition check_cleanup (implicits placement : nat) (variadic : bool)
          (ft : function_type_ type) : M unit :=
        let* _ := guard (erase_sugar ft.(ft_return) = Tvoid) in
        let* _ := guard (length ft.(ft_params) = S (implicits + placement)) in
        let* _ := guard (variadic = false \/ ft.(ft_arity) = Ar_Variadic) in
        mret ().

      (** The type [ty] of an exception object is the type [t] of its
          initializer. In a template, [t] can be dependent although [ty] is
          not, as in <<throw N>> with <<template <int N> >>. *)
      Definition check_exception_type (ty t : decltype) : M unit :=
        let* _ := guard (ty <> Tvoid) in
        let* _ := guard (is_dependentT t \/ erase_sugar ty = erase_sugar t) in
        mret ().

      Definition gl_or_ptr (t : decltype) : M (ValCat * exprtype) :=
        match t with
        | Tptr t => mret (Prvalue, t)
        | Tref t => mret (Lvalue, t)
        | Trv_ref t => mret (Xvalue, t)
        | _ => mfail
        end.

      Definition vc_to_type (vc : ValCat) : exprtype -> decltype :=
        match vc with
        | Prvalue => Tptr
        | Lvalue => Tref
        | Xvalue => Trv_ref
        end.

      Fixpoint check_list' (from : name) (ts : list exprtype) (result : name) : M () :=
        let* (gd : GlobDecl) := global from in
        (* A class with virtual bases only converts (statically) to its
           non-virtual bases. *)
        let bases :=
          match gd with
          | Gstruct st => Some st.(s_bases)
          | Gvstruct vs => Some vs.(vs_struct).(s_bases)
          | _ => None
          end
        in
        match bases with
        | Some bases =>
            let check nm :=
              List.existsb (fun '(b, _) => bool_decide (type_of_classname b = Tnamed nm)) bases
            in
            match ts with
            | nil =>
                if check result then
                  mret tt
                else
                  throw ("invalid base class "%bs, from, result)
            | Tnamed next :: ts =>
                if check next then
                  check_list' next ts result
                else
                  throw ("invalid base class "%bs, from, result)
            | t :: _ =>
                throw ("invalid class in chain "%bs, t)

            end
        | _ =>
            throw ("not a class "%bs, from)
        end.
      Definition check_list (from : exprtype) (ts : list exprtype) (result : exprtype) : M () :=
        unless_dependent (from :: result :: ts) $
        match drop_qualifiers from , drop_qualifiers result with
        | Tnamed bc , Tnamed rc =>
            check_list' bc ts rc
        | _ , _ =>
            throw ("cast does not start and end on named types "%bs, from, result)
        end.

      (** [check_vbase from result]: [result] is a virtual base class of
          [from] (see [Cderived2vbase]). *)
      Definition check_vbase (from : exprtype) (result : exprtype) : M () :=
        unless_dependent [from; result] $
        match drop_qualifiers from , drop_qualifiers result with
        | Tnamed fc , Tnamed rc =>
            let* (gd : GlobDecl) := global fc in
            match gd with
            | Gvstruct vs =>
                if List.existsb (fun '(b, _) => bool_decide (type_of_classname b = Tnamed rc)) vs.(vs_vbases)
                then mret tt
                else throw ("invalid virtual base class "%bs, fc, rc)
            | _ =>
                throw ("not a class with virtual bases "%bs, fc)
            end
        | _ , _ =>
            throw ("cast does not start and end on named types "%bs, from, result)
        end.

      Definition of_cast (c : Cast) (base : decltype) : M decltype :=
        let require_float t :=
          match t with
          | Tfloat_ _ => mret tt
          | _ => throw ("floating point required"%bs, t)
          end
        in
        let require_integral t :=
          match t with
          | Tnum _ _ | Tbool | Tchar_ _ | Tenum _ => mret tt
          | _ => throw ("integral type required"%bs, t)
          end
        in
        match c with
        | Cdependent t
        | Cbitcast t
        | Clvaluebitcast t => mret t
        | Cl2r
        | Cl2r_bitfield =>
            let* et := requireGL base in
            (* let* _ := requirePR dt >>= require_eq (drop_qualifiers et) in *)
            mret $ drop_qualifiers et
        | Cl2r_bitcast t =>
            let* et := requireGL base in
            (* let* _ := requirePR dt >>= require_eq (drop_qualifiers et) in *)
            mret $ drop_qualifiers t
        | Cnoop t => mret t
        | Carray2ptr =>
            let k cv base :=
              match base with
              | Tarray ty _
              | Tincomplete_array ty
              | Tvariable_array ty _ =>
                  let res := Tptr $ tqualified cv ty in
                  (* let* _ := require_eq t res in *)
                  mret res
              | _ => mfail
              end
            in
            (* An aligned typedef of an array type gives an array object a
               [Trealigned] type. *)
            requireGL base >>= fun base => qual_norm k (unrealign_head base)
        | Cfun2ptr =>
            let* base := requireL base in
            let* _ := require_functype base in
            (* let* _ := require_eq t (Tptr base) in *)
            mret $ Tptr base
        | Cint2ptr t
        | Cptr2int t => mret t
        | Cptr2bool => mret Tbool
        | Cderived2base ls t =>
            let* '(bvc, bt) := gl_or_ptr base in
            qual_norm (fun cv t =>
                         let* '(rvc, rt) := gl_or_ptr t in
                         (* Clang gives an lvalue cast when a [const B&]
                            binds to an xvalue of a derived class. *)
                         let* _ := guard (bvc = rvc \/ (bvc <> Prvalue /\ rvc <> Prvalue)) in
                         let* _ := check_list bt ls rt in
                         mret $ vc_to_type rvc $ tqualified cv rt) t

        | Cbase2derived ls t =>
            let* '(bvc, bt) := gl_or_ptr base in
            qual_norm (fun cv t =>
                         let* '(rvc, rt) := gl_or_ptr t in
                         let* _ := guard (bvc = rvc \/ (bvc = Lvalue /\ rvc = Xvalue)) in
                         let* _ := check_list rt ls bt in
                         mret $ vc_to_type rvc $ tqualified cv rt) t

        | Cderived2vbase t =>
            let* '(bvc, bt) := gl_or_ptr base in
            qual_norm (fun cv t =>
                         let* '(rvc, rt) := gl_or_ptr t in
                         let* _ := guard (bvc = rvc \/ (bvc = Lvalue /\ rvc = Xvalue)) in
                         let* _ := check_vbase bt rt in
                         mret $ vc_to_type rvc $ tqualified cv rt) t

        | Cintegral t => mret t
        | Cint2bool => mret Tbool
        | Cnull2ptr t =>
            let* _ :=
              match drop_qualifiers (to_exprtype base).2 with
              | Tnullptr | Tnum _ _ => mret tt
              | _ => throw ("source of null2ptr cast must be nullptr or integral type"%bs, base)
              end
            in
            let* _ :=
              match t with
              | Tptr _ | Tnullptr => mret ()
              | _ => throw ("destination of null2ptr cast must be a pointer"%bs, t)
              end
            in
            mret t
        | Cfloat2int t =>
            let* _ := require_float base in
            let* _ := require_integral t in
            mret t
        | Cfloat2bool =>
            let* _ := require_float base in
            mret Tbool
        | Cint2float t =>
            let* _ := require_integral base in
            let* _ := require_float t in
            mret t
        | Cfloat t =>
            let* _ := require_float base in
            let* _ := require_float t in
            mret t
        | Cnull2memberptr t
        | Cbuiltin2fun t
        | Cctor t => mret t
        | C2void => mret Tvoid
        | Cuser => mret base
        | Cdynamic to => mret to
        | Cunsupported _ to => mret to
        end.

      Definition not_const (t : exprtype) : M _ :=
        guard (Is_true $ qual_norm (fun cv _ => negb $ q_const cv) t).

      Definition not_volatile (t : exprtype) : M _ :=
        guard (Is_true $ qual_norm (fun cv _ => negb $ q_const cv) t).


      Definition supports_inc_dec (t : exprtype) : M _ :=
        match t with
        | Tnum _ _
        | Tchar_ _
        | Tfloat_ _
        | Tptr _ => mret ()
        | _ => throw "can not increment or decrement bool"%bs
        end.

      Definition field_type (fld : field_name.t) (ms : list Member) : M type :=
        match List.find (fun m => bool_decide (m.(mem_name) = fld)) ms with
        | Some m => mret $ normalize_type m.(mem_type)
        | None => throw ("failed to find field "%bs, fld)
        end.

      (** Whether [cpp.prog] dropped the symbol [n] ([dropped_symbols]). *)
      Definition is_dropped (n : name) : M bool :=
        readerT.asks (fun '(tu, _, _, _) => tu.(ext_dropped) n).

      (** The type of the global or field [n]. A reference to a dropped symbol
          at the type [ty] is unsupported, not ill-typed: no fact about the
          symbol is available, so its type is [ty]. The same applies to a
          member of a template, which the translation unit does not have. *)
      Definition type_of_global_or_field (n : name) (ty : decltype) : M decltype :=
        let* osym := readerT.asks (fun '(tu, _, _, _) => tu.(ext_symbols) n) in
        match osym with
        | Some sym => mret sym
        | None =>
            let* dropped := is_dropped n in
            if (dropped : bool) || is_dependentN n then mret ty else
            match n with
            | Nscoped cls fld =>
                let* gd := global cls in
                match gd with
                | Gstruct st => field_type fld st.(s_fields)
                | Gvstruct vs => field_type fld vs.(vs_struct).(s_fields)
                | Gunion un => field_type fld un.(u_fields)
                | _ => throw ("global scope is not an aggregate "%bs, cls, gd)
                end
            | _ => throw ("failed to find global "%bs, n)
            end
        end.

      Definition class_type (t : type) : M name :=
        match class_name t with
        | Some cls => mret cls
        | None => throw ("not a class type "%bs, t)
        end.

      Definition constructed_class (t : type) : M name :=
        match class_name t with
        | Some cls => mret cls
        | None =>
            match array_type t with
            | Some ety => class_type ety
            | None => throw ("constructor result is not a class or class array "%bs, t)
            end
        end.

      Fixpoint check_constructor_result (c : name) (t : type) : M unit :=
        match t with
        | Tnamed nm => trace "constructor result"%pstring $ require_eq c nm
        | Tarray ety _ => check_constructor_result c ety
        | Tqualified _ ty | Tattributed _ ty => check_constructor_result c ty
        | _ => throw ("not a constructor type "%pstring, t, " expected type is "%pstring, c)
        end.

      (** [check_stmt_value v t]: a statement expression ([Estmt]) with the
          value [v] has the type [t]. The value of its last statement
          initializes a prvalue of the same type without the cv-qualifiers.
          The type of the last statement can have cv-qualifiers, for example
          in a call of a function that returns <<const int>>. *)
      Definition check_stmt_value (v : stmt_value) (t : exprtype) : M unit :=
        let check_value vt :=
          unless_dependent [vt; t] $
          let* vt := requirePR vt in
          trace ("value of a statement expression"%bs, vt, t) $
          const () <$> guard (same_but_alignment (drop_qualifiers vt) t)
        in
        match v with
        | Vnone => require_eq t Tvoid
        | Vtype vt => check_value vt
        | Vtype_or_none vt =>
            if bool_decide (t = Tvoid) then mret () else check_value vt
        | Vunsupported => mret ()
        end.

      Fixpoint is_throw (e : Expr) : bool :=
        match e with
        | Ethrow _ _ _ | Erethrow => true
        | Ebf_glvalue e => is_throw e
        | _ => false
        end.

      (** The operands [thn] and [els] of a conditional operator have the type
          [t] of the result. If only one operand is a <<throw>>, it does not
          affect [t] (https://www.eel.is/c++draft/expr.cond#2). *)
      Definition check_cond_operands (t : decltype)
          (thn : Expr) (tthn : decltype) (els : Expr) (tels : decltype) : M unit :=
        let check et :=
          or_dependent [thn; els]
            (unless_dependent [t; et] $ require_same_type t et) $ mret ()
        in
        match is_throw thn , is_throw els with
        | true , false => check tels
        | false , true => check tthn
        | _ , _ => let* _ := check tthn in check tels
        end.

      (** The type of [e] in <typing.v>. *)
      Definition shallow_type (e : Expr) : M decltype :=
        match decltype.of_expr e with
        | None =>
            if is_dependentE e then mret Tauto
            else throw ("shallow failed to typecheck "%bs, e)
        | Some t => mret t
        end.

      Definition of_expr_body (e : Expr) : M decltype :=
        trace e $
        let* result :=
        match e return M decltype with
        | Eparam X => mret $ Tresult_param X
        | Eunresolved_global on => mret $ Tresult_global on
        | Eunresolved_sizeof_pack _ t =>
            let* size_t := ask_size_t in
            const size_t <$> guard (t = size_t)
        (* The type of these nodes contains the types of the operands as in
           <typing.v>, thus without [adjust_prvalue]. *)
        | Eunresolved_unop _ e1 =>
            let* _ := of_expr e1 in
            shallow_type e
        | Eunresolved_binop _ l r =>
            let* _ := of_expr l in
            let* _ := of_expr r in
            shallow_type e
        | Eunresolved_call _ es =>
            let* _ := traverse (T:=eta list) of_expr es in
            shallow_type e
        | Eunresolved_member_call _ obj es =>
            let* _ := of_expr obj in
            let* _ := traverse (T:=eta list) of_expr es in
            shallow_type e
        | Eunresolved_parenlist (Some t) es => mret t (* Tresult_parenlist t <$> traverse (T:=eta list) of_expr es *)
        | Eunresolved_parenlist None _ => mret Tauto
        | Eunresolved_initlist (Some t) es => mret t (* Tresult_parenlist t <$> traverse (T:=eta list) of_expr es (* TODO: this is a bit awkward, do we need [Tresult_parenlist] at all? isn't it always going to be the type? *) *)
        | Eunresolved_initlist None _ => mret Tauto
        | Eunresolved_member obj _ =>
            let* _ := of_expr obj in
            shallow_type e

        | Evar ln t =>
            let* vt := var_type ln in
            (* type type annotation on a variable is a [decltype]. *)
            let* _ := require_same_type t vt in
            mret $ tref QM t
        | Eenum_const n c =>
            let* ct := type_of_constant n c in
            let* _ := require_eq (Tenum n) ct in
            mret $ Tenum n
        | Eglobal nm ty =>
            let* from_env := type_of_global_or_field nm (normalize_type ty) in
            trace ("from_env = "%bs, from_env) $
            let* size_t := ask_size_t in
            (* A redeclaration may name the variable at a type that differs
               only by its alignment ([same_but_alignment]). *)
            let* _ := if bool_decide (same_but_alignment from_env (normalize_type ty)) ||
                         bool_decide (normalize_type ty ∈ builtin_allocation_types size_t nm)
                      then mret ()
                      else require_eq from_env (normalize_type ty) in
            mret $ tref QM (normalize_type ty)
        | Eglobal_member nm ty =>
            match nm with
            | Nscoped cls _ =>
              mret $ Tmember_pointer (Tnamed cls) ty
            | _ => mfail
            end

        | Echar _ t =>
            match t with
            | Tchar_ _
            | Tuchar | Tschar => mret t
            | _ => mfail
            end
        | Estring chars t =>
            mret $ Tref $ Tarray (Tconst t) (1 + literal_string.lengthN chars)
        | Eunresolved_string_literal t =>
            mret $ Tref $ Tincomplete_array (Tconst t)
        | Eint _ t =>
            let* _ := guard (t ∈ [Tchar;Tuchar;Tschar;Tshort;Tushort;Tint;Tuint;Tlong;Tulong;Tlonglong;Tulonglong]) in
            mret t
        | Ebool _ => mret Tbool
        | Efloat ft _ => mret $ Tfloat_ ft
        | Eunop op e t =>
            let* et := of_expr e in
            let check et :=
              let* et := requirePR et in
              (* Like [Bunsupported] in [of_binop], an unsupported operator has
                 the type cpp2v recorded; whether it is supported is not a
                 typing question (see [supported.v]). *)
              let* t' := if op is Uunsupported _ then mret t else of_unop op et >>= requirePR in
              require_same_type t t'
            in
            let* _ := or_dependent [e] (check et) $ if_builtin [et] $ check (decay et) in
            mret t
        | Ebinop op l r t =>
            (* TODO (NAMES): i still need to check that the operation is permitted at this type *)
            let* lt := of_expr l in
            let* rt := of_expr r in
            of_binop op lt rt t
        | Ederef e t =>
            let* et := of_expr e in
            let check et := require_ptr et >>= require_same_type t in (* TODO: redundant type *)
            let* _ := or_dependent [e] (check et) $ if_builtin [et] $ check (decay et) in
            mret $ Tref t
        | Eaddrof e =>
            let* t := of_expr e >>= requireGL in
            mret $ Tptr t
        | Eassign le re t
        | Ebf_assign le re t =>
            let* lt := of_expr le in
            let* rt := of_expr re in
            let check_left :=
              let* lt := requireL lt in
              let* _ := not_const lt in
              require_same_type lt t
            in
            let check_right :=
              let* lt := requireL lt in
              let* rt := requireR rt in
              (* An assignment to an under-aligned object stores a value of its
                 underlying type. *)
              require_same_type (unrealign (drop_qualifiers lt)) rt
            in
            let* _ := or_dependent [le; re] check_left $ if_builtin [lt] check_left in
            let* _ :=
              or_dependent [le; re] check_right $
                const () <$> guard (Is_true $ negb $ never_converts (to_exprtype lt).2 re rt)
            in
            mret $ Tref t
        | Eassign_op op le re t
        | Ebf_assign_op op le re t =>
            (* TODO (NAMES): i still need to check that the operation is permitted at this type *)
            let* lt := of_expr le in
            let* rt := of_expr re in
            let check_left :=
              let* lt := requireL lt in
              (* For <<volatile>>, C++20 deprecates <<op=>>, <<++>> and <<-->>,
                 but permits them
                 (https://www.eel.is/c++draft/depr.volatile.type). *)
              let* _ := not_const lt in
              require_same_type lt t
            in
            let* _ := or_dependent [le; re] check_left $ if_builtin [lt; rt] check_left in
            let* _ := or_dependent [le; re] (const () <$> requireR rt) $ mret () in
            mret $ Tref t

        | Epreinc e t
        | Epredec e t
        | Ebf_preinc e t
        | Ebf_predec e t =>
            let* lt := of_expr e in
            let check :=
              let* lt := requireL lt in
              let* _ := require_same_type lt t in (* TODO: redundant type *)
              let* _ := not_const lt in
              (* An under-aligned object is updated at its underlying type. *)
              supports_inc_dec (drop_qualifiers (unrealign_head lt))
            in
            let* _ := or_dependent [e] check $ if_builtin [lt] check in
            mret $ Tref t
        | Epostinc e t
        | Epostdec e t
        | Ebf_postinc e t
        | Ebf_postdec e t =>
            let* lt := of_expr e in
            let check :=
              let* lt := requireL lt in
              let* _ := not_const lt in
              (* The result is a value of the underlying type of an
                 under-aligned object, without cv-qualifiers. *)
              let lt := adjust_prvalue (unrealign_head lt) in
              let* _ := require_same_type lt t in (* TODO: redundant type *)
              supports_inc_dec lt
            in
            let* _ := or_dependent [e] check $ if_builtin [lt] check in
            mret t

        | Eseqand le re
        | Eseqor le re =>
            let* lt := of_expr le in
            let* rt := of_expr re in
            let* _ := or_dependent [le; re] (testable lt) $ dependent_testable lt in
            let* _ := or_dependent [le; re] (testable rt) $ dependent_testable rt in
            mret Tbool
        | Ecomma e1 e2
        | Ebf_comma e1 e2 =>
            let* _ := of_expr e1 in
            of_expr e2
        | Ecall f es =>
            let* ft := of_expr f >=> require_ptr >=> require_functype in
            let* ts := traverse (T:=eta list) of_expr es in
            let* _ :=
              trace ("checking arguments "%bs, ft.(ft_arity), ft.(ft_params), ts) $
              check_args ft.(ft_arity) ft.(ft_params) ts in
            mret $ adjust_prvalue ft.(ft_return)
        | Eexplicit_cast _ t e =>
            let t := adjust_prvalue t in
            let* et := of_expr e in
            (* The operand can also have a type without the adjustment, for
               example in <<CE{1}>> with <<typedef const E CE;>>. *)
            let* _ := require_same_type t (adjust_prvalue et) in
            mret t
        | Ecast c e => of_expr e >>= of_cast c
        | Emember arrow e _ mut t =>
            (* TODO NAMES TYPING: [Emember false Xvalue] is an [Xvalue] *)
            let* edt := of_expr e >>= arrow_deref_get arrow in
            of_member edt mut t
        | Ebitfield arrow e _ t =>
            (* typed like [Emember arrow e (Nid _) false t] *)
            let* edt := of_expr e >>= arrow_deref_get arrow in
            of_member edt false t
        | Ebf_glvalue e => of_expr e
        | Ebf_andclean e => of_expr e
        | Emember_ignore arrow eobj e =>
            let* _ := of_expr eobj >>= if arrow then require_ptr else mret in
            of_expr e
        | Emember_call arrow f obj es =>
            let* objT := of_expr obj >>= arrow_deref arrow in
            let* tes := traverse (T:=eta list) of_expr es in
            let* ft :=
              match f with
              | inl (_, _, ft) => require_functype ft
              | inr e =>
                  let* ft := of_expr e in
                  match ft with
                  | Tmember_pointer cls (Tfunction ft) =>
                      mret ft
                  | _ => mfail
                  end
              end
            in
            let* _ :=
              trace ("checking arguments "%bs, ft.(ft_arity), ft.(ft_params), tes) $
              check_args ft.(ft_arity) ft.(ft_params) tes in
            mret $ adjust_prvalue ft.(ft_return)

        | Eoperator_call _ f es =>
            let* tes := traverse (T:=eta list) of_expr es in
            let* '(result, fargs, args_to_check) :=
              match f with
              | operator_impl.Func _ ft =>
                  let* ft := require_functype ft in
                  mret (ft.(ft_return), ft.(ft_params), tes)
              | operator_impl.MFunc _ ct ft =>
                  let* ft := require_functype ft in
                  match ct with
                  | Static =>
                      let checked_args :=
                        match tes with
                        | _ :: args => args
                        | _ => []
                        end
                      in
                      mret (ft.(ft_return), ft.(ft_params), checked_args)
                  | Direct
                  | Virtual =>
                      (* TODO: the type of the member function does not currently
                         contain the [Tmember_pointer] type *)
                      let* objT :=
                        match tes with
                        | obj :: _ => mret [obj]
                        | _ => mret []
                        end
                      in
                      mret (ft.(ft_return), objT ++ ft.(ft_params), tes)
                  end
              end
            in
            let* _ := check_args Ar_Definite fargs args_to_check in
            mret $ adjust_prvalue result
        | Esubscript e1 e2 t =>
            let* t1 := of_expr e1 in
            let* t2 := of_expr e2 in
            of_subscript t1 t2 t
        | Esizeof te t
        | Ealignof te t =>
            let* _ :=
              match te with
              | inl t => mret ()
              | inr e => const () <$> of_expr e
                              (* TODO NAMES TYPING: the expression can refer to a field. *)
              end
            in
            let* size_t := ask_size_t in
            const size_t <$> guard (t = size_t)
        | Etypeid te t =>
            let* _ :=
              match te with
              | inl _ => mret ()
              | inr e => const () <$> (of_expr e >>= requireGL)
              end
            in
            mret $ Tref t
        | Eoffsetof _ _ t => mret t
        | Econstructor f es t =>
            let* cls := is_constructor f in
            let* gty := type_of_global f in
            let* ft := require_functype gty in
            let* tes := traverse (T:=eta list) of_expr es in
            (* NOTE: constructors get an extra leading argument for <<this>> *)
            let* _ := check_args ft.(ft_arity) ft.(ft_params) (Tptr (Tnamed cls) :: tes) in
            let* _ := check_constructor_result cls t in
            mret t
        | Einherited_constructor f vars t =>
            let* cls := is_constructor f in
            let* gty := type_of_global f in
            let* ft := require_functype gty in
            let* tes := traverse (T:=eta list) var_type vars in
            (* NOTE: constructors get an extra leading argument for <<this>> *)
            let* _ := map2 require_same_type ft.(ft_params) (Tptr (Tnamed cls) :: tes) in
            let* _ := check_constructor_result cls t in
            mret t

        | Elambda n es =>
            let* tes := traverse (T:=eta list) of_expr es in
            (* TODO: check the arguments to the constructor / the fields *)
            mret $ Tnamed n
        | Eimplicit e => of_expr e
        | Eimplicit_init t =>
            (**
          "References cannot be value-initialized".

          https://en.cppreference.com/w/cpp/language/value_initialization
             *)

            let* _ := requirePR t in
            mret t
        | Eif tst thn els t
        | Ebf_if tst thn els t =>
            let* _ := of_expr tst >>= require_testable tst in
            let* tthn := of_expr thn in
            let* tels := of_expr els in
            let* _ := check_cond_operands t thn tthn els tels in
            mret t
        | Eif2 x lete tst thn els t =>
            (* [Eopaque_ref x] is the value of [lete]. *)
            let* lt := of_expr lete in
            with_var (localname.opaque x) lt $
              let* _ := of_expr tst >>= require_testable tst in
              let* tthn := of_expr thn in
              let* tels := of_expr els in
              let* _ := check_cond_operands t thn tthn els tels in
              mret t
        | Ethis t =>
            let* pt := require_ptr t in
            let* this := ask_this in
            let* _ := unless_dependent [pt; this] $ require_eq pt this in
            mret t
        | Enull => mret Tnullptr
        | Einitlist es oe t =>
            let* _ := traverse (T:=eta list) of_expr es in
            let* _ :=
              match oe with
              | None => mret tt
              | Some e => const tt <$> of_expr e
              end
            in
            mret t
        | Einitlist_union _ oe t =>
            let* _ :=
              match oe with
              | None => mret tt
              | Some e => const tt <$> of_expr e
              end
            in
            mret t
        | Einitlist_std e t =>
            (**
            The sub-expression is the backing array of
            <https://eel.is/c++draft/dcl.init.list#5>, i.e. a glvalue of type
            <<const E[N]>>. The node itself is a prvalue of class type.

            NOTE this is *weaker* than what [wp_init_initlist_std] in
            ../logic/expr.v requires: that rule needs the array's extent, so it
            applies only to [Tarray], whereas [array_type] below also accepts
            [Tincomplete_array] and [Tvariable_array]. [dcl.init.list#5] fixes
            the type to <<const E[N]>>, so clang cannot produce those here, but
            a node accepted by <<cpp2v --check-types>> is not by that fact alone
            one the rule applies to.
            *)
            let* bt := of_expr e in
            let* cls :=
              match drop_qualifiers t with
              | Tnamed cls => mret cls
              | _ => mfail
              end
            in
            (* <<E>> comes from the class, and the backing array's element type
               must then be <<const E>>; see [std_initializer_list_element]
               above for why <<E>> is not read off the array instead. *)
            let* ety := of_option $ std_initializer_list_element cls in
            let* aety := of_option $ array_type $ drop_reference bt in
            let* _ :=
              if bool_decide (aety = tqualified QC ety) then mret () else mfail
            in
            mret t
        | Enew (alloc, alloc_ty) aes nf aty osz oinit ocleanup =>
            let* ats := traverse (T:=eta list) of_expr aes in
            let* afty := require_functype alloc_ty in
            let* _ :=
              let* _ := guard (afty.(ft_return) = Tptr Tvoid) in
              let* size_t := ask_size_t in
              let* params :=
                match afty.(ft_params) return M (list decltype) with
                | t :: params =>
                    if bool_decide (t = size_t) then mret params
                    else trace (Bad_allocation_function_args afty.(ft_params)) $ mfail
                | args => trace (Bad_allocation_function_args args) $ mfail
                end
              in
              let variadic := bool_decide (afty.(ft_arity) = Ar_Variadic) in
              let passes_align := bool_decide (nf = new_form.Allocating true) in
              (* In [operator new(size_t, ...)], the ellipsis takes the
                 alignment. *)
              let ellipsis_align := passes_align && variadic && bool_decide (params = []) in
              let* params :=
                if passes_align && negb ellipsis_align then
                  match params with
                  | _ :: params => mret params
                  | _ => trace (Bad_allocation_function_args afty.(ft_params)) mfail
                  end
                else
                  mret params
              in
              let* _ := check_args afty.(ft_arity) params ats in
              match ocleanup with
              | None => mret tt
              | Some (new_cleanup.mk (_, free_ty) pass_size pass_align) =>
                  let* ffty := require_functype free_ty in
                  let implicits :=
                    ((if pass_size then 1 else 0) +
                     (if pass_align && negb ellipsis_align then 1 else 0))%nat
                  in
                  check_cleanup implicits (length params) variadic ffty
              end
            in
            let* _ :=
              match osz with
              | None => mret tt
              | Some sz =>
                  let* tsz := of_expr sz in
                  let check t := guard (Is_true $ is_arithmetic t) in
                  or_dependent [sz] (const () <$> check tsz) $
                    if_builtin [tsz] $ const () <$> check (decay tsz)
              end
            in
            let* _ :=
              match oinit with
              | None => mret tt
              | Some init => let* _ := of_expr init in mret tt (* TODO: check result type against [aty] *)
              end
            in
            mret $ Tptr aty
        | Edelete _ _ del e ty =>
            let* et := of_expr e in
            let check et := require_ptr et >>= require_same_type ty in (* TODO: constness check? *)
            let* _ := or_dependent [e] (check et) $ if_builtin [et] $ check (decay et) in
            mret Tvoid
        | Eandclean e => of_expr e
        | Ematerialize_temp e vc =>
            let* _ := guard (vc <> Prvalue) in
            of_exprtype vc <$> (of_expr e >>= requirePR)
        | Eatomic _ es t =>
            let* tes := traverse (T:=eta list) of_expr es in
            mret t
        | Estmt s t =>
            let* v := of_stmt s in
            let* _ := check_stmt_value v t in
            mret t
        | Eva_arg e t =>
            let* _ := of_expr e in (* TODO: what type should this have? *)
            mret $ normalize t
        | Epseudo_destructor arr t e =>
            let* et := of_expr e >>= arrow_deref arr in
            let* _ := unless_dependent [t; et] $ require_eq t (drop_qualifiers et) in
            mret Tvoid
        | Earrayloop_init n e level len e2 t =>
            (* [Eopaque_ref n] is the array [e]. The result has the same type,
               but can have other cv-qualifiers and another alignment. *)
            let* et := of_expr e in
            let* aty := requireGL et in
            let* size_t := ask_size_t in
            let* et2 :=
              with_var (localname.arrayloop_index level) size_t $
                       with_var (localname.opaque n) et $
                of_expr e2 in
            let* _ :=
              trace ("copy of an array "%bs, aty, t, len) $
              match unrealign_head (split_qualifiers t).2 ,
                    unrealign_head (split_qualifiers aty).2 with
              | Tarray ety n , Tarray ety' n' =>
                  let* _ := guard (n = len /\ n' = len) in
                  let* _ := unless_dependent [ety; ety'] $ require_same_type ety ety' in
                  can_initialize ety et2
              | _ , _ => unless_dependent [aty; t] mfail
              end
            in
            mret t
        | Earrayloop_index n t =>
            let* _ := var_type (localname.arrayloop_index n) >>= require_eq t in
            mret t (* always pr-values? *)
        | Eopaque_ref n t =>
            (* The type and the value category are those of the expression
               that [Eif2] or [Earrayloop_init] binds. *)
            let* vt := var_type (localname.opaque n) in
            let* _ := guard (is_unknown vt \/ to_valcat t = to_valcat vt) in
            let* _ := unless_dependent [t; vt] $ require_same_type t vt in
            mret t
        | Eunsupported _ t => mret t
        | Ethrow ty _ init =>
            let* tinit := of_expr init in
            (* [ty] decides which handlers match, so it must be the type of
               [init]. A type-dependent operand has no initialization yet. *)
            let* _ :=
              if is_dependentT ty then mret () else check_exception_type ty tinit
            in
            mret Tvoid
        | Erethrow => mret Tvoid
        end
        in
        let* _ :=
          (* NOTE: this is a consistency check between "shallow typing" (implemented in <typing.v>)
             and "deep typing" (implemented here) *)
          match decltype.of_expr e with
          | None =>
              (* <typing.v> has no type for some nodes with a dependent
                 subexpression, for example for the address of <<p->n>>. *)
              if is_dependentE e then mret ()
              else throw ("shallow failed to typecheck (term, expected)"%bs, e, result)
          | Some shallow =>
            (* The shallow type of a prvalue does not have the adjustment, and
               thus also not the type of a temporary that is materialized from
               the prvalue. *)
            let adjust t :=
              match normalize t with
              | Trv_ref t => Trv_ref (adjust_prvalue t)
              | _ => adjust_prvalue t
              end
            in
            trace ("type mismatch"%bs, result, shallow) $
            require_same_type (adjust result) (adjust shallow)
          end
        in
        mret result.
    End fixpoint.

    Definition big_op `{Mon : monoid.Monoid m} `{Traverse T} (ls : T m) : m :=
      writer.value $ traverse (F:=writer.M m) (T:=T) (writer.tell) ls.

    Section var_decl.
      Context (of_expr : Expr -> M decltype).

      Definition check_binding (d : BindingDecl) : M bindings :=
        match d with
        | Bvar lname ty init =>
            let* t := of_expr init in
            let* _ := initialize ty init t in
            mret ({| _bindings := [(lname, ty)] |})
        | Bbind lname ty init =>
            let* t := of_expr init in
            let* _ :=
              or_dependent [init]
                (unless_dependent [ty; t] $ requireGL t >>= can_initialize ty) $
                mret ()
            in
            mret ({| _bindings := [(lname, ty)] |})
        end.

      (** [init] initializes a variable of type [ty]. A string literal can
          initialize an array with the same type of elements and with at least
          the same length (https://www.eel.is/c++draft/dcl.init.string). *)
      Definition check_init (ty : decltype) (init : Expr) : M unit :=
        let* t := of_expr init in
        match init , unrealign_head (split_qualifiers ty).2 , (split_qualifiers (drop_reference t)).2 with
        | Estring _ _ , Tarray ety n , Tarray ety' n' =>
            trace (Can_initialize ty t) $
            let* _ := unless_dependent [ety; ety'] $ require_same_type ety ety' in
            const () <$> guard (n' <= n)%N
        | _ , _ , _ => initialize ty init t
        end.

      Definition check_decl (d : VarDecl) : M bindings :=
        trace d
        match d with
        | Dvar lname ty oinit =>
            let* _ :=
              match oinit with
              | None => mret tt
              | Some init =>
                  with_var lname ty $ check_init ty init
              end
            in
            mret ({| _bindings := [(lname, ty)] |})
        | Ddecompose e v ds =>
            let* t := of_expr e in
            let* (bindings : list bindings) := with_var v t $ traverse (T:=eta list) check_binding ds in
            mret $ big_op bindings
        | Dinit _ nm ty oinit =>
            let* _ :=
              match oinit with
              | None => mret tt
              | Some init =>
                  check_init ty init
              end
            in
            mret monoid.monoid_unit
        | Dvla_bounds es =>
            let* _ := traverse (T:=eta list) (fun e => of_expr e >>= requirePR) es in
            mret monoid.monoid_unit
        end.

    End var_decl.

    Section stmt.
      Context (of_expr : Expr -> M decltype).

      Notation check_decl := (check_decl of_expr) (only parsing).

      (** Each declaration can use the variables of the declarations before
          it, for example in <<int x = 1, y = x;>>. *)
      Fixpoint check_decls (ds : list VarDecl) : M bindings :=
        match ds with
        | nil => mret monoid.monoid_unit
        | d :: ds =>
            let* b := check_decl d in
            let* bs := with_bindings b $ check_decls ds in
            mret (monoid.monoid_op b bs)
        end.

      (** The value of the block [ss] as the body of a statement expression.
          [v] is the value of the statements before [ss]. *)
      Definition check_block (check_stmt : Stmt -> M (bindings * stmt_value))
          : stmt_value -> list Stmt -> M stmt_value :=
        fix block v ss :=
          match ss with
          | nil => mret v
          | s :: ss =>
              let* '(b, v') := check_stmt s in
              let v :=
                match s , v with
                | Sseq nil , Vtype t => Vtype_or_none t (* [Sskip] *)
                | Sseq nil , _ => v
                | _ , _ => v'
                end
              in
              with_bindings b $ block v ss
          end.

      Fixpoint check_stmt_body (s : Stmt) : M (bindings * stmt_value) :=
        let check_stmt := check_stmt_body in
        trace s
        match s with
        | Sgoto _ => mret (∅, Vnone)
        | Slabeled _ s => check_stmt s
        | Sexpr e =>
            pair monoid.monoid_unit ∘ Vtype <$> of_expr e
        | Sdefault | Scase _ | Sbreak | Scontinue => mret (∅, Vnone)
        | Sseq ss =>
            let* _ := check_block check_stmt Vnone ss in
            mret (∅, Vnone)
        | Sif os vd tst thn els =>
            let* '(bs, ret) := from_option check_stmt (mret (monoid.monoid_unit, Vnone)) os in
            with_bindings bs $
            let* ds := from_option check_decl (mret monoid.monoid_unit) vd in
            with_bindings ds $
            let* _ :=
              let* _ := of_expr tst >>= require_testable tst in
              let* _ := check_stmt thn in
              check_stmt els
            in mret (∅, Vnone)
        | Sif_consteval thn els =>
            let* _ := check_stmt thn in
            let* _ := check_stmt els in
            mret (∅, Vnone)
        | Sswitch os vd tst b =>
            let* '(bs, ret) := from_option check_stmt (mret (monoid.monoid_unit, Vnone)) os in
            with_bindings bs $
            let* ds := from_option check_decl (mret monoid.monoid_unit) vd in
            with_bindings ds $
            let* _ :=
              let* _ := of_expr tst >>= require_switchable tst in
              check_stmt b
            in mret (∅, Vnone)
        | Swhile vd tst body =>
            let* ds := from_option check_decl (mret monoid.monoid_unit) vd in
            let* _ :=
              with_bindings ds $
                let* _ := of_expr tst >>= require_testable tst in
                check_stmt body
            in mret (∅, Vnone)
        | Sdo s tst =>
            let* _ := check_stmt s in
            let* _ := of_expr tst >>= require_testable tst in (* TODO *)
            mret (∅, Vnone)
        | Sfor init decl tst incr body =>
            let* '(ds, _) := from_option check_stmt (mret (monoid.monoid_unit, Vnone)) init in
            let* _ := with_bindings ds $
              let* cs := from_option check_decl (mret monoid.monoid_unit) decl in
              with_bindings cs $
                let* _ := from_option (fun e => of_expr e >>= require_testable e) (mret tt) tst in
                let* _ := from_option (fun e => let* _ := of_expr e in mret tt) (mret tt) incr in
                check_stmt body
            in mret (∅, Vnone)
        | Sdecl ds =>
            let* b := check_decls ds in
            mret (b, Vnone)
        | Sreturn None =>
            let* ret := ask_return in
            let* _ := unless_dependent [ret] $ require_eq Tvoid (drop_qualifiers ret) in
            mret (∅, Vnone)
        | Sreturn (Some e) | Sreturn_nrvo _ e =>
            let* ret := ask_return in
            let* t := of_expr e in
            let* _ := initialize ret e t in
            mret (∅, Vnone)
        | Sattr _ s =>
            check_stmt s (* TODO: confirm scope *)
        | Sasm _ _ ins outs args =>
            let* _ := traverse (T:=eta list) (fun ab => of_expr ab.2) ins in
            let* _ := traverse (T:=eta list) (fun ab => of_expr ab.2) outs in
            mret (∅, Vnone)
        (* Not a typing question, like [Eunsupported] (see [supported.v]). It
           binds nothing, so a declaration it stands for leaves later uses of
           the variable unbound. *)
        | Sunsupported _ => mret (∅, Vunsupported)
        | Stry _ body hs =>
            let* _ := check_stmt body in
            let check_handler (h : Handler) : M unit :=
              match h with
              | Hcatch ox t oinit s =>
                  (* <https://eel.is/c++draft/except.handle#1> *)
                  let* _ :=
                    match drop_qualifiers t with
                    (* [T&&] can become an lvalue reference in an instance. *)
                    | Trv_ref t => let* _ := guard (is_dependentT t) in mret tt
                    | Tvoid | Tfunction _
                    | Tarray _ _ | Tincomplete_array _ | Tvariable_array _ _ => mfail
                    | _ => mret tt
                    end
                  in
                  let* _ :=
                    match oinit with
                    | Some init =>
                        (* [Eopaque_ref 0] is the exception object, an lvalue. *)
                        with_var (localname.opaque 0) (Tref (drop_qualifiers t)) $
                          of_expr init >>= can_initialize t
                    | None =>
                        (* A variable of class type has an initializer. *)
                        if drop_qualifiers t is Tnamed _ then
                          let* _ := guard (is_dependentT t) in
                          mret tt
                        else mret tt
                    end
                  in
                  let* _ := from_option (fun x => with_var x t) id ox $ check_stmt s in
                  mret tt
              | Hcatch_all s => let* _ := check_stmt s in mret tt
              end
            in
            let* _ := traverse (T:=eta list) check_handler hs in
            mret (∅, Vnone)
        end.
    End stmt.

    Fixpoint of_expr (e : Expr) : M decltype :=
      of_expr_body of_expr check_stmt e
    (** The body of a function or of a statement expression. *)
    with check_stmt (s : Stmt) : M stmt_value :=
      match s with
      | Sseq ss => trace s $ check_block (check_stmt_body of_expr) Vnone ss
      | _ => snd <$> check_stmt_body of_expr s
      end.


    Definition Merr : Set -> Set :=
      readerT.M ext_tu (trace.M Error.t).

    Definition lift_reader {S S' T M} (f : S -> S') (m : readerT.M S' M T) : readerT.M S M T :=
      readerT.mk $ fun s => readerT.run m (f s).

    Definition check_func (f : Func) : Merr unit :=
      match f.(f_body) with
      | None => mret ()
      | Some (Impl body) =>
          readerT.mk $ fun tu =>
            const () <$> readerT.run (with_bindings {| _bindings := f.(f_params) |} $ check_stmt body)
              (tu, f.(f_return), None, [])
      | Some (Builtin _) => mret ()
      end.

    Definition classname_to_type : classname -> type :=
      Tnamed.

    Definition check_method (m : Method) : Merr unit :=
      match m.(m_body) with
      | Some (UserDefined s | CompilerProvided s) =>
          readerT.mk $ fun tu =>
          let this_type := tqualified m.(m_this_qual) $ classname_to_type m.(m_class) in
          const () <$> readerT.run (with_bindings {| _bindings := m.(m_params) |} $ check_stmt s) (tu, m.(m_return), Some this_type, [])
      | _ => mret ()
      end.

    Definition check_ctor (c : Ctor) : Merr unit :=
      match c.(c_body) with
      | Some (UserDefined (inits, body) | CompilerProvided (inits, body)) =>
          readerT.mk $ fun tu =>
          readerT.run (with_bindings {| _bindings := c.(c_params) |} $
                         let* _ := traverse (T:=eta list) (fun init => of_expr init.(init_init)) inits in
                         const () <$> check_stmt body) (tu, Tvoid, Some (classname_to_type c.(c_class)), [])
      | _ => mret ()
      end.

    Definition check_dtor (d : Dtor) : Merr unit :=
      match d.(d_body) with
      | Some (UserDefined body | CompilerProvided body) =>
          readerT.mk $ fun tu =>
          readerT.run (const () <$> check_stmt body) (tu, Tvoid, Some (classname_to_type d.(d_class)), [])
      | _ => mret ()
      end.

    Definition check_obj_value (o : ObjValue) : Merr unit :=
      readerT.trace (breadcrumb o)
      match o with
      | Ovar _ oinit =>
          match oinit with
          | global_init.Init init =>
              readerT.mk $ fun tu =>
              const () <$> readerT.run (of_expr init) (tu, Tvoid, None, []) (* Tvoid isn't really correct here *)
          | _ => mret tt
          end
      | Ofunction f => check_func f
      | Omethod m => check_method m
      | Oconstructor c => check_ctor c
      | Odestructor d => check_dtor d
      end.

  End with_lang.

  End internal.

  Definition tu_to_ext (tu : translation_unit) : internal.ext_tu :=
    {| internal.ext_symbols nm := fmap (M:=fun t => option t) type_of_value $ tu.(symbols) !! nm
    ; internal.ext_types nm := types tu !! nm
    ; internal.ext_abi := tu.(abi)
    ; internal.ext_dropped nm := List.existsb (fun n => bool_decide (n = nm)) tu.(dropped_symbols) |}.

  Definition of_expr (tu : translation_unit) (e : Expr) : trace.M Error.t decltype :=
     readerT.run (internal.of_expr e) (tu_to_ext tu, Tvoid, None, []).

  Definition check_tu (tu : translation_unit) : trace.M Error.t unit :=
    let fn (nm_v : name * ObjValue) :=
      trace (breadcrumb nm_v.1) $ internal.check_obj_value nm_v.2
    in
    let* _ := readerT.run (traverse (T:=eta list) fn $ NM.elements tu.(symbols)) $ tu_to_ext tu in
    mret tt.
End decltype.

Module exprtype.
Section exprtype.
  Context (tu : translation_unit).

  Definition of_expr (e : Expr) : option (ValCat * exprtype) :=
    trace.runO $ decltype.to_exprtype <$> decltype.of_expr tu e.

  Definition of_expr_drop (e : Expr) : option exprtype :=
    trace.runO $ drop_reference <$> decltype.of_expr tu e.

  Definition of_expr_check (P : ValCat -> Prop) `{!∀ vc, Decision (P vc)}
      (e : Expr) : option exprtype :=
    of_expr e >>= fun p => guard (P p.1) ;; mret p.2.

End exprtype.
End exprtype.

(** ** Tests for [Einitlist_std]

    <https://eel.is/c++draft/dcl.init.list#5> requires the result to be
    <<std::initializer_list<E>>> and the backing array to be <<const E[N]>> for
    that same <<E>>. Checking that here means a malformed node is reported by
    <<cpp2v --check-types>> instead of surfacing as an unprovable goal deep in
    a proof. *)
Section Einitlist_std_tests.
  (** <<const int[3]>>, the backing array for both <<std::initializer_list<int> >>
      and <<std::initializer_list<const int> >>: the <<const>> that
      [dcl.init.list#5] adds is idempotent, so the array does not determine which
      of the two classes is being built. *)
  #[local] Definition backing : Expr :=
    Ematerialize_temp
      (Einitlist [Eint 1 Tint; Eint 2 Tint; Eint 3 Tint] None
         (Tarray (Tconst Tint) 3)) Xvalue.
  #[local] Definition accepts (t : type) : bool :=
    if trace.runO (decltype.of_expr empty (Einitlist_std backing t))
    then true else false.

  Succeed Example TEST_accept :
    accepts (Tstd_initializer_list Tint) = true := eq_refl.

  (** Accepted: <<E>> may itself be <<const>>-qualified, and then <<const E>> is
      <<E>>. Both this and [TEST_accept] are legitimate, which is why <<E>> has
      to come from the class -- see [std_initializer_list_element] above. *)
  Succeed Example TEST_accept_const_elem :
    accepts (Tstd_initializer_list (Tconst Tint)) = true := eq_refl.

  (** Rejected: the template argument disagrees with the array element type. *)
  Succeed Example TEST_reject_elem :
    accepts (Tstd_initializer_list Tbool) = false := eq_refl.
  (** Rejected: a class that is not <<std::initializer_list>>. *)
  Succeed Example TEST_reject_class :
    accepts (Tnamed (Nglobal (Nid "my_span"))) = false := eq_refl.
  (** Rejected: not a class type at all. *)
  Succeed Example TEST_reject_prim : accepts Tint = false := eq_refl.
  (** Rejected: the sub-expression is not a backing array. *)
  Succeed Example TEST_reject_nonarray :
    (if trace.runO (decltype.of_expr empty
                      (Einitlist_std (Eint 1 Tint) (Tstd_initializer_list Tint)))
     then true else false) = false := eq_refl.
End Einitlist_std_tests.
