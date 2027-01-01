(*
 * Copyright (c) 2020-2024 BlueRock Security, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)
(**
 * Semantics of expressions
 * (expressed in weakest pre-condition style)
 *)
Require Import skylabs.prelude.numbers.
Require Import skylabs.iris.extra.proofmode.proofmode.

Require Import skylabs.lang.cpp.syntax.
Require Import skylabs.lang.cpp.syntax.supported.
Require Import skylabs.lang.cpp.semantics.
Require Import skylabs.lang.cpp.logic.pred.
Require Import skylabs.lang.cpp.logic.path_pred.
Require Import skylabs.lang.cpp.logic.heap_pred.
Require Import skylabs.lang.cpp.logic.raw.
Require Import skylabs.lang.cpp.logic.const.
Require Import skylabs.lang.cpp.logic.operator.
Require Import skylabs.lang.cpp.logic.arr.
Require Import skylabs.lang.cpp.logic.destroy.
Require Import skylabs.lang.cpp.logic.initializers.
Require Import skylabs.lang.cpp.logic.wp.
Require Import skylabs.lang.cpp.logic.call.
Require Import skylabs.lang.cpp.logic.core_string.
Require Import skylabs.lang.cpp.logic.translation_unit.
Require Import skylabs.lang.cpp.logic.dispatch.
Require Import skylabs.lang.cpp.logic.dynamic_cast.
Require Import skylabs.lang.cpp.logic.func.
Require Import skylabs.iris.extra.bi.errors.

#[local] Arguments ERROR {_ _} _%_bs.
#[local] Arguments UNSUPPORTED {_ _} _%_bs.
#[local] Arguments UNREACHABLE {_ _} _%_bs.

(**
[std_initlist_ctor_available tu cls aety] holds when [cls] declares the
constructor that [wp_init_initlist_std] reduces [Einitlist_std] to.

NOTE [Nctor] names carry their parameter types, so finding [std_initlist_ctor]
under this name *is* finding the <<(const E*, size_t)>> signature; there is
nothing further to compare. See [std_initlist_ctor] in ../syntax/types.v for why
that signature, and not another, is the one we target.

It lives here rather than beside [std_initlist_ctor] because
<<syntax/translation_unit.v>> requires <<syntax/types.v>>, so [types.v] cannot
mention a [translation_unit].
*)
Definition std_initlist_ctor_available
    (tu : translation_unit) (cls : name) (aety : type) : bool :=
  match tu.(symbols) !! std_initlist_ctor tu.(abi) cls aety with
  | Some (Oconstructor _) => true
  | _ => false
  end.

(** ** The object expression of a virtual call through a virtual base

[receiver_shape_of ct obj] classifies the object expression [obj] of a
member call. For a virtual call whose object expression is an implicit
conversion to a virtual base (as clang prints <<a->f()>> when [f] is
declared in a virtual base of the class of <<a>>), the C++ rule is about
the object that <<a>> designates, not about the converted pointer
([class.cdtor]/4), so the call rules treat it separately ([RVbase]). An
explicit conversion (<<static_cast<V*>(a)->f()>>) is an [Eexplicit_cast]:
the object expression designates the converted object, and the call is
[RPlain].

KNOWN GAP (accepted): an implicit conversion to a non-virtual base is
[RPlain], and the rules check only the converted receiver. So in the
constructor of [B], a base of [D], the call <<d->f()>> with <<d : D*>> is
undefined ([class.cdtor]/4: the object expression designates [D]), but a
proof dispatches it on [B]'s identity and calls [B::f], as clang and gcc
do (SkyLabsAI/BRiCk#610). *)
Variant receiver_shape : Set :=
| RPlain
| RVbase (e0 : Expr) (vbase_ty : type) (nv : option (list type * type))
  (** [obj] is [Ecast (Cderived2vbase vbase_ty) e0], possibly under one
      implicit conversion [Cderived2base path ty] ([nv = Some (path, ty)]) *)
| RUnsupported.

(** [has_implicit_vbase e]: [e], seen through implicit conversions to
    non-virtual bases and no-op conversions, is an implicit conversion to a
    virtual base. *)
Notation has_implicit_vbase := walk.implicit_vbase (only parsing).

Definition receiver_shape_of (ct : dispatch_type) (obj : Expr) : receiver_shape :=
  match ct with
  | Virtual =>
      match obj with
      | Ecast (Cderived2vbase t) e0 => RVbase e0 t None
      | Ecast (Cderived2base path t) (Ecast (Cderived2vbase t') e0) => RVbase e0 t' (Some (path, t))
      | _ => if has_implicit_vbase obj then RUnsupported else RPlain
      end
  | _ => RPlain
  end.

(** The supported check ([walk.receiver] in [syntax/supported.v]) reports
    the receivers that the call rules do not support. *)
Lemma receiver_shape_of_RUnsupported ct obj :
  receiver_shape_of ct obj = RUnsupported <-> walk.unsupported_receiver ct obj = true.
Proof.
  rewrite /receiver_shape_of /walk.unsupported_receiver.
  destruct ct; [|done..].
  by repeat case_match.
Qed.

(** The class of an object expression of type [ty], through a pointer if
    [arrow]. *)
Definition receiver_class (arrow : bool) (ty : type) : option globname :=
  match drop_qualifiers <$> (if arrow then unptr ty else Some (drop_reference ty)) with
  | Some (Tnamed cls) => Some cls
  | _ => None
  end.

Definition arrow_aggregate_type (arrow : bool) (t : decltype) : option (ValCat * type_qualifiers * name) :=
  if arrow then
    match drop_qualifiers t with
    | Tptr pt =>
        match decompose_type pt with
        | (cv, Tnamed n) => Some (Lvalue, cv, n)
        | _ => None
        end
    | _ => None
    end
  else
    let '(vc, et) := decltype.to_exprtype t in
    if bool_decide (vc = Prvalue)
    then None
    else
      match decompose_type et with
      | (cv, Tnamed nm) => Some (vc, cv, nm)
      | _ => None
      end.

Definition subscript_scheme (e1 e2 : Expr) : option (bool * ValCat * type) :=
  let array_type :=
    qual_norm (fun cv ty =>
        match ty with
        | Tarray ety _
        | Tincomplete_array ety
        | Tvariable_array ety _ => Some $ tqualified cv ety
        | _ => mfail
        end)
  in
  let guard_arithmetic ty v := if is_arithmetic ty then v else None in
  match drop_qualifiers $ decltype_of_expr e1 , drop_qualifiers $ decltype_of_expr e2 with
  | Tref aty , ity => guard_arithmetic ity $ (fun t => (true, Lvalue, t)) <$> array_type aty
  | Trv_ref aty , ity => guard_arithmetic ity $ (fun t => (true, Xvalue, t)) <$> array_type aty
  | Tptr ety , ity => guard_arithmetic ity $ Some (true, Prvalue, ety)
  | ity , Tref aty => guard_arithmetic ity $ (fun t => (false, Lvalue, t)) <$> array_type aty
  | ity , Trv_ref aty => guard_arithmetic ity $ (fun t => (false, Xvalue, t)) <$> array_type aty
  | ity , Tptr ety => guard_arithmetic ity $ Some (false, Prvalue, ety)
  | _ , _ => None
  end.

Section with_tu.
  Variable (tu : translation_unit).

  Definition zero_init_val (ty : type) : option val :=
    match representation_type tu ty with
    | Tnullptr | Tptr _  => Some $ Vptr nullptr
    (* | Tmember_pointer _ _ *)
    | Tchar_ _ => Some $ Vchar 0
    | Tbool => Some $ Vbool false
    | Tnum _ _ => Some $ Vint 0
    | Tfloat_ f => Some $ Vfloat f (float_value.zero f)
    | _ => None
    end.
End with_tu.

Definition marg_types (t : functype) : option (list type * function_arity) :=
  match t with
  | Tfunction {| ft_cc:=cc ; ft_arity:=ar ; ft_params := _ :: args |} =>
      (* we drop the first argument which is for [this] *)
      Some (args, ar)
  | _ => None
  end.

Definition fill_initlist (desiredsz : N) (es : list Expr) (f : Expr) : list Expr :=
  let actualsz := N.of_nat (length es) in
  es ++ replicateN (desiredsz - actualsz) f.

(** [default_init_this cls this] is <<this>> in the default member initializers
    of the class [cls], for the initializer list of an object at [this].

    It is the object in initialization
    (<https://eel.is/c++draft/expr.prim.this#1>). But in an anonymous struct or
    union, GCC does not follow C++: it gives <<this>> the type of the class that
    contains it, and adds the offset of the anonymous member two times for
    <<this->a>> (SkyLabsAI/BRiCk#839). So there is no <<this>> there, and a proof
    that needs it is stuck.

    The name shows this: cpp2v gives an anonymous struct or union the name
    [Nfirst_child] or [Nanon]. Some other classes without a name also have such
    a name, for example the class of <<struct { int a; } xs[2];>>. *)
Definition default_init_this (cls : globname) (this : ptr) : option ptr :=
  match cls with
  | Nglobal (Nfirst_child _ | Nanon _ | Nanonymous)
  | Nscoped _ (Nfirst_child _ | Nanon _ | Nanonymous) => None
  | _ => Some this
  end.

(** [elem_init ρ this e] is the region and the expression that initialize a
    member of an object, for the element [e] of its initializer list in the
    region [ρ]. [this] is that of [default_init_this].

    In a default member initializer, the local variables and the variadic
    arguments in [ρ] are not in scope. See [Edefault_init]. *)
Definition elem_init (ρ : region) (this : option ptr) (e : Expr) : region * Expr :=
  match e with
  | Edefault_init e => (Remp this None Tvoid, e)
  | _ => (ρ, e)
  end.

(** Whether [e] is a default member initializer in an initializer list. *)
Definition is_default_init (e : Expr) : bool :=
  if e is Edefault_init _ then true else false.

(** [EXPR_DEFS] has the definitions of [Expr]. It has no axioms.
    A model instantiates it to state the rules that it proves. *)
Module Type EXPR_DEFS
    (Import WPE : WPE_SIG)
    (Import CONST : CONST_SIG)
    (Import DESTROY : DESTROY_F WPE CONST)
    (Import INITIALIZERS : INITIALIZERS_F WPE CONST DESTROY)
    (Import CALL : CALL_F WPE CONST DESTROY INITIALIZERS).
  (* Needed for [Unfold wp_test] *)
  #[local] Arguments wp_test [_ _ _ _] _ _ _.
  #[local] Open Scope free_scope.

  Section with_resolve.
    Context `{Σ : cpp_logic} {resolve:genv}.
    Variables (tu : translation_unit) (ρ : region).

    #[local] Notation wp_lval := (wp_lval tu ρ).
    #[local] Notation wp_xval := (wp_xval tu ρ).
    #[local] Notation wp_operand := (wp_operand tu ρ).
    #[local] Notation wp_initialize := (wp_initialize tu ρ).
    #[local] Notation wp_test := (wp_test tu ρ).
    #[local] Notation wp_discard := (wp_discard tu ρ).
    #[local] Notation wp_glval := (wp_glval tu ρ).
    #[local] Notation wp_args := (wp_args tu ρ).
    #[local] Notation interp := (interp tu).

    (** The value for the corresponding character literal.

        Because characters are represented uniformly as [N] within the syntax,
        special handling is necessary for the types <<signed char>> and <<unsigned char>>
        which are both represented using [Vint].

        The injection for <<unsigned char>> is trivial, but for <<signed char>>
        we effectively interpret the value as an <<unsigned char>> and use
        the casting logic to cast it to a <<signed char>>.
     *)
    Definition char_literal (char_type : type) : option (N -> val) :=
      match char_type with
      | Tchar_ _ => Some $ fun n => Vchar n
      | Tnum int_rank.Ichar Unsigned => Some $ fun n => Vint $ Z.of_N n
      | Tnum int_rank.Ichar Signed =>
          let bits := bitsize.bitsN $ int_rank.bitsize (genv_abi resolve) int_rank.Ichar in
          Some $ fun n => Vint $ of_char bits Unsigned bits Signed n
      | _ => None
      end.

    (* The contents of an array initialized by a string literal with the given values.
       The [ls] does *not* contain the trailing <<NULL>> value. *)
    Definition fit_to_array (sz : N) (ls : list N) : option (list N) :=
      if bool_decide (sz <= lengthN ls)%N
      then None (* the string must fit in the array: <https://eel.is/c++draft/dcl.init.string#2> *)
      else Some $ ls ++ replicateN (sz - lengthN ls)%N 0%N.

    (* [read_decl p t Q] "returns" the reference referred to by
       the pointer [p] when the declaration has type [t]. If the resulting value
       is [r], then [has_type (Vref r) (Tref $ drop_references t)].

       This logic encapsulates the handling of globals, locals, and members
       that have reference type. In this case, the reference being returned
       is the one that the reference location points to. If the location's
       type is not a reference, then the pointer is returned *after* it is
       checked to be strictly valid.
     *)
    Definition read_decl (p : ptr) (t : type) (Q : ptr -> mpred) :=
      match drop_qualifiers t with
      | Tref ty
      | Trv_ref ty =>
          Exists r,
          (Exists q, p |-> primR (Tref $ erase_qualifiers ty) q (Vref r) ** True) //\\ Q r
          (* The rules for [primR] guarantee [reference_to ty r] *)
      | _ => reference_to (erase_qualifiers t) p ** Q p
      end.

    Definition read_arrow (arrow : bool) (e : Expr) (Q : ptr -> FreeTemps.t -> mpred) : mpred :=
      (if arrow then
         match unptr $ drop_qualifiers $ type_of e with
         | Some t =>
             letI* base, free := wp_operand e in
             match base with
             | Vptr p => reference_to (erase_qualifiers t) p ** Q p free
             | _ => False
             end
         | _ => False
         end
       else
         wp_glval e Q)%I.

    Lemma read_arrow_frame arrow e Q Q' :
      Forall p free, Q p free -* Q' p free
      |-- read_arrow arrow e Q -* read_arrow arrow e Q'.
    Proof.
      rewrite /read_arrow.
      iIntros "K".
      case_match.
      { case_match; try iIntros "[]".
        iApply wp_operand_frame. reflexivity.
        iIntros (??); case_match; eauto.
        iIntros "[$ X]"; iApply "K"; iApply "X". }
      { iApply wp_glval_frame; eauto. reflexivity. }
    Qed.

    (**
       [Emember_ignore arrow obj e] represents:
       - <<obj->e>> if <<arrow = true>>, or
       - <<obj.e>> if <<arrow = false>>
       in both cases, <<e>> is a global object, e.g. [Eenum_const] or [Eglobal].
       The <<obj>> argument is evaluated but the value is not consumed.
     *)

    Definition wp_ignore_obj (arrow : bool) (e : Expr) (Q : FreeTemps.t -> mpred) : mpred :=
      read_arrow arrow e (fun _ => Q).

    Definition wp_ptr (vc : ValCat) (e : Expr) (Q : ptr -> FreeTemps.t -> epred) : mpred :=
      match vc with
      | Prvalue => wp_operand e $ fun v free => Exists p, [| v = Vptr p |] ** Q p free
      | Lvalue => wp_lval e Q
      | Xvalue => wp_xval e Q
      end.

    Lemma wp_ptr_frame vc e Q Q' :
      Forall p free, Q p free -* Q' p free |-- wp_ptr vc e Q -* wp_ptr vc e Q'.
    Proof.
      rewrite /wp_ptr.
      case_match; iIntros "X";
        [ iApply wp_lval_frame
        | iApply wp_operand_frame
        | iApply wp_xval_frame ]; try reflexivity; eauto.
      { iIntros (??) "Y"; iDestruct "Y" as (?) "[% Y]".
        iExists _; iFrame "%". iApply "X"; eauto. }
    Qed.

    (* TOOD: This should be extended to support [Vchar] when <<e>> is a
       character type. In this case, the result should be the result of
       integral promotion.
     *)
    Definition wp_int (e : Expr) (Q : Z -> FreeTemps.t -> epred) : mpred :=
      letI* v, free := wp_operand e in
      Exists z, [| v = Vint z |] ** Q z free.

    Lemma wp_int_frame e Q Q' :
      Forall p free, Q p free -* Q' p free |-- wp_int e Q -* wp_int e Q'.
    Proof.
      rewrite /wp_int.
      iIntros "X"; iApply wp_operand_frame; try reflexivity.
      { iIntros (??) "Y"; iDestruct "Y" as (?) "[% Y]".
        iExists _; iFrame "%". iApply "X"; eauto. }
    Qed.

    (* The semantics of pre- and post- increment/decrement.

       NOTE: This function assumes that [ty1] is the LHS and that the result will
             that type.

       [pre_op] and [post_op] compute on an under-aligned object
       ([Trealigned n t]) at its underlying type [t] ([unrealign_head]), and access
       it at its own type.
     *)
    Definition inc_dec_op (op : BinOp) (ty : type) (v : val) : val -> mpred :=
      if is_arithmetic ty then
        match promote_integral tu ty with
        | Some ity => fun v_result =>
            Exists v' v'',
              [| conv_int tu ty ity v v' |] **
              eval_binop tu op ity ity ity v' (Vint 1) v'' **
              [| conv_int tu ity ty v'' v_result |]
        | None => fun _ => UNSUPPORTED ""
        end
      else if is_pointer ty then
            (* use eval_binop_impure *)
             fun v_result => eval_binop tu op ty Tint ty v (Vint 1) v_result
      else fun _ => UNSUPPORTED "cast-op".

    Definition pre_op (b : BinOp) (ty : type) (e : Expr) (Q : ptr -> FreeTemps.t -> mpred) : mpred :=
      let ety := erase_qualifiers $ type_of e in
      wp_lval e (fun a free => Exists v v',
                   (inc_dec_op b (unrealign_head ety) v v' ** True) //\\
                   (a |-> primR ety 1$m v **
                      (a |-> primR ety 1$m v' -* Q a free))).

    Definition post_op (b : BinOp) (ty : type) (e : Expr) (Q : val -> FreeTemps.t -> mpred) : mpred :=
      let ety := erase_qualifiers $ type_of e in
      wp_lval e (fun a free => Exists v v',
                   (inc_dec_op b (unrealign_head ety) v v' ** True) //\\
                   (a |-> primR ety 1$m v **
                      (a |-> primR ety 1$m v' -* Q v free))).

    Definition strong_ordering_result_name cmp_res : PrimString.string :=
      match cmp_res with
      | Lt => "less"
      | Eq => "equal"
      | Gt => "greater"
      end.

    Definition partial_ordering_result_name (cmp_res : option comparison) : PrimString.string :=
      match cmp_res with
      | Some Lt => "less"
      | Some Eq => "equivalent"
      | Some Gt => "greater"
      | None => "unordered"
      end.

    Definition cmp_res_name (te1 : type) (v1 v2 : val) : option PrimString.string :=
      match te1, v1, v2 with
      | Tnum sz sgn, Vint a, Vint b =>
        (* from arith_as *)
        if bool_decide (int_rank.t_le int_rank.Iint sz) then
          let cmp_res := Z.compare a b in
          Some (strong_ordering_result_name cmp_res)
        else
          None
      | Tfloat_ fty, Vfloat f a, Vfloat f' b =>
        match decide (f = fty), decide (f' = fty) with
        | left H, left H' =>
          let a' := eq_rect f float_type.car a fty H in
          let b' := eq_rect f' float_type.car b fty H' in
          let cmp_res := float_value.value_compare a' b' in
          Some (partial_ordering_result_name cmp_res)
        | _, _ => None
        end
      | _, _, _ => None
      end.

    (*
    Casts that occur in initialization expressions.
    Since object has not truly been initialized yet, the [const]ness can change.
    *)
    Variant noop_cast_type : Set :=
    | AddConst    (_ : type)
    | RemoveConst (_ : type)
    | Nothing. (* a real no-op *)

    Definition classify_cast (from to : type) : option noop_cast_type :=
      let '(from_cv, from_ty) := decompose_type from in
      let '(to_cv, to_ty) := decompose_type to in
      if bool_decide (erase_qualifiers from_ty = erase_qualifiers to_ty) then
        if bool_decide (from_cv = to_cv) then
          Some Nothing
        else if bool_decide (from_cv = merge_tq QC to_cv) then
               Some (RemoveConst from_ty)
             else if bool_decide (to_cv = merge_tq QC from_cv) then
                    Some (AddConst to_ty)
                  else None
      else None. (* conservatively fail *)

    Record unsupported_init_noop_cast (e : Expr) (from to : type) : Set := {}.

    Definition int2bool_not_num (v : val) : Set.
    Proof. exact unit. Qed.

    Definition ptr2bool_not_ptr (v : val) : Set.
    Proof. exact unit. Qed.

    (* Determine if a 0-constant of this type can be used as a pseudonym for <<nullptr>> *)
    Definition can_represent_null (ty : type) : bool :=
      match ty with
      | Tnum _ _ => true
      | _ => false
      end.

    Definition UNSUPPORTED_reinterpret_cast (ty1 ty2 : type) : mpred.
    Proof. exact False%I. Qed.

    (** the ternary operator [_ ? _ : _] has the value category
     * of the "then" and "else" expressions (which must be the same).
     * We express this with 4 rules, one for each of [wp_lval],
     * [wp_operand], [wp_xval], and [wp_init].
     *)
    Definition wp_cond {T} (wp : Expr -> (T -> FreeTemps.t -> epred) -> mpred) : Prop :=
      forall ty tst th el (Q : T -> FreeTemps -> mpred),
        Unfold WPE.wp_test (wp_test tst (fun c free =>
           if c
           then wp th (fun v free' => Q v (free' >*> free))
           else wp el (fun v free' => Q v (free' >*> free))))
        |-- wp (Eif tst th el ty) Q.

    (** Gets the type used in an expression like `sizeof` and `alignof` *)
    Definition get_type (ety : type + Expr) : type :=
      match ety with
      | inl ty => ty
      | inr e => type_of e
      end.

    (** [wp_call ooe pfty f es Q] calls [f] taking the arguments from the
        evaluations of [es] and then acts like [Q].
        [pfty] is the type that the call is being carried out using,
        i.e. the syntactic type of the function (it is a pointer type).

        NOTE that the AST *must* insert implicit casts for casting
             qualifiers so that the types match up exactly up to top-level
             qualifiers, e.g. <<foo(const int)>> will be passed a value of
             type <<int>> (not <<const int>>). the issue with type-level
             qualifiers is addressed through the use of [normalize_type]
             below.
     *)
    Definition wp_call (ooe : evaluation_order.t) (pfty : type) (f : Expr) (es : list Expr)
      (Q : ptr -> FreeTemps -> epred) : mpred :=
      [| tu ⊧ resolve |] -*
      match unptr pfty with
      | Some fty =>
        let fty := normalize_type fty in
        match as_function fty with
        | Some targs =>
            let eval_f Q := wp_operand f (fun v fr => Exists fp, [| v = Vptr fp |] ** Q fp fr) in
            letI* fps, vs, ifree, free :=
               wp_args ooe [eval_f] (targs.(ft_params), targs.(ft_arity)) es in
            match fps with
            | [fp] => |> wp_fptr fty fp vs (fun v => interp ifree $ Q v free)
            | _ => UNREACHABLE ("wp_args did not return a singleton list for pre", fps)
            end
        | _ => False
        end
      | None => False
      end.

    Lemma wp_call_frame eo pfty f es Q Q' :
      Forall ps free, Q ps free -* Q' ps free |-- wp_call eo pfty f es Q -* wp_call eo pfty f es Q'.
    Proof.
      rewrite /wp_call.
      case_match; eauto.
      case_match; eauto.
      iIntros "K X Y".
      iSpecialize ("X" with "Y"); iRevert "X".
      iApply wp_args_frame.
      { simpl. iSplit; eauto.
        iIntros (??) "K". iApply wp_operand_frame. reflexivity.
        iIntros (??) "X". iDestruct "X" as (?) "[A B]".
        iExists _; iFrame "A". iApply "K"; eauto. }
      { iIntros (????).
        repeat case_match; eauto.
        iIntros "X"; iNext.
        iRevert "X". iApply wp_fptr_frame.
        iIntros (?). iApply interp_frame; iApply "K". }
    Qed.

    (** [dispatch ct] performs dispatch on the function with the call type.

        Note that BRiCk considers [dispatch] to be something that occurs inside
        the "function" (i.e. after function entry <https://eel.is/c++draft/expr.call#note-7>).
        This aligns with the semantics of calling a [virtual] function through
        a member pointer, e.g. [(obj.*foo)(a,b,c)] when [foo] is a pointer to
        a [virtual] member function. The standard implementation of this pattern
        is to have the representation of member function pointers be closures
        that perform [virtual] resolution if necessary.
     *)
    Definition dispatch (ct : dispatch_type) (fty : functype) (fn : obj_name) (this_type : type)
      (obj : ptr) (args : list ptr) (Q : ptr -> epred) : mpred :=
      let fty := normalize_type fty in
      match ct with
      | Virtual =>
          match decompose_type this_type with
          | (tq, Tnamed cls) =>
              letI* fimpl_addr, impl_class, thisp := resolve_virtual obj cls fn in
              let this_type := tqualified tq (Tnamed impl_class) in
              |> wp_mfptr this_type fty fimpl_addr (thisp :: args) Q
          | _ => False
          end
      | Direct => |> wp_mfptr this_type fty (_global fn) (obj :: args) Q
      | Static => |> wp_fptr fty (_global fn) args Q
      end.

    Lemma dispatch_frame ct fty fn this_type obj args Q Q' :
      (Forall p, Q p -* Q' p)
      |-- dispatch ct fty fn this_type obj args Q -*
          dispatch ct fty fn this_type obj args Q'.
    Proof.
      rewrite /dispatch.
      iIntros "Q".
      repeat case_match; try iIntros "[]".
      { iApply resolve_virtual_frame.
        iIntros (???). iIntros "X"; iNext; iRevert "X"; iApply wp_mfptr_frame. eauto. }
      { iIntros "X"; iNext; iRevert "X"; iApply wp_mfptr_frame. eauto. }
      { iIntros "X"; iNext; iRevert "X"; iApply wp_fptr_frame. eauto. }
    Qed.

    (** [wp_mcall invoke ooe obj fty es Q] calls a member function on [obj].
        The function being called is embedded in the [invoke] function which
        handles the difference between virtual and direct dispatch.

        NOTE that the AST *must* insert implicit casts for casting qualifiers so
             that the types match up exactly up to top-level qualifiers, e.g.
             [foo(const int)] will be passed a value of type [int] (not [const
             int]). the issue with type-level qualifiers is addressed through
             the use of [normalize_type] below. *)

    Definition wp_mcall (arrow : bool) (invoke : ptr -> list ptr -> (ptr -> epred) -> mpred)
      ooe (obj : Expr) (fty : functype) (es : list Expr)
      (Q : ptr -> FreeTemps -> epred) : mpred :=
      [| tu ⊧ resolve |] -*
      let fty := normalize_type fty in
      match args_for <$> as_function fty with
      | Some targs =>
        letI* this, args, ifree, free := wp_args ooe [read_arrow arrow obj] targs es in
        match this with
        | [this] => invoke this args (fun v => interp ifree $ Q v free)
        | _ => False
        end
      | _ => False
      end.

    Lemma wp_mcall_frame arrow f this this_type fty es Q Q' :
      Forall p free, Q p free -* Q' p free
      |-- (Forall p ps Q Q', (Forall p, Q p -* Q' p) -* f p ps Q -* f p ps Q') -*
          wp_mcall arrow f this this_type fty es Q -* wp_mcall arrow f this this_type fty es Q'.
    Proof.
      rewrite /wp_mcall.
      case_match; eauto.
      iIntros "Q f X Y".
      iSpecialize ("X" with "Y"); iRevert "X".
      iApply wp_args_frame.
      { simpl. iSplitL; eauto. rewrite /wp.Mframe.
        iIntros (??) "X". iApply read_arrow_frame. eauto. }
      iIntros (????).
      case_match; try iIntros "[]".
      case_match; try iIntros "[]".
      iApply "f". iIntros (?); iApply interp_frame; iApply "Q".
    Qed.

    (** [explicit_dtor_ok tu ct f]: the member call of [f] is not an explicit
        destructor call (<<g.~G()>>, a [Direct] call of [Nscoped c Ndtor]) on a
        class [c] with virtual bases, or on a class that [tu] does not know.
        Such a call destroys the complete object, virtual bases included
        ([class.dtor]/13), but the function of [c]'s destructor is the
        destructor of a base subobject ([wp_dtor]), which leaves the virtual
        bases alive. The call is not supported. *)
    Definition explicit_dtor_ok (ct : dispatch_type) (f : obj_name) : bool :=
      match ct, f with
      | Direct, Nscoped c Ndtor =>
          match tu.(types) !! c with
          | Some (Gstruct _) | Some (Gunion _) | Some (Gopaque _) => true
          | _ => false
          end
      | _, _ => true
      end.

    (** [vbase_invoke arrow e0 vty nv cls invoke] is the [invoke] of a
        virtual call (on the class [cls]) whose object expression is an
        implicit conversion of [e0] to the virtual base of type [vty]
        ([RVbase]). [wp_mcall] evaluates [e0] to [pa]; this converts [pa] as
        [wp_operand_cast_derived2vbase] does, then along [nv].

        [class.cdtor]/4: during the construction or destruction of an object
        [x], the call is undefined if the object expression designates a
        subobject of the complete object that is not [x] or a base of [x]. The
        identity of the converted receiver was set by the constructor or
        destructor of [x], so its path starts with the class of [x]. The
        token of [pa] tells where [pa] is: its path starts with the same class
        only if [pa] is in [x]; a built sibling of [x] has the empty path.
        Outside construction and destruction both paths start with the class
        of the complete object. *)
    Definition vbase_invoke (arrow : bool) (e0 : Expr) (vty : type) (nv : option (list type * type))
        (cls : globname) (invoke : ptr -> list ptr -> (ptr -> epred) -> mpred)
        : ptr -> list ptr -> (ptr -> epred) -> mpred :=
      fun pa args K =>
        match receiver_class arrow (type_of e0), receiver_class arrow vty with
        | Some derived, Some vbase =>
            let off := match nv with
                       | None => Some o_id
                       | Some (path, ty) =>
                           receiver_class arrow ty ≫= fun base =>
                           derived_to_base_ty vbase (path ++ [Tnamed base])
                       end in
            match off with
            | Some off =>
                Exists pvb path q, vbase_ptr derived vbase pa pvb **
                pa |-> derivationR derived path q **
                (pa |-> derivationR derived path q -*
                 ((Exists path' q', (pvb ,, off) |-> derivationR cls path' q' **
                     [| path <> [] /\ head path = head path' |] ** True) //\\
                  invoke (pvb ,, off) args K))
            | None => ERROR ("member call: receiver conversion", vty, nv)
            end
        | _, _ => ERROR ("member call: receiver classes", type_of e0, vty)
        end.

    (** [dtor_complete_invoke ct cls] is the [invoke] of an explicit destructor
        call (<<g.~G()>>, [Direct], or <<p->~V()>>, [Virtual]) that destroys
        the complete object of a class with virtual bases, virtual bases
        included ([class.dtor]/13). The general rules do not cover this call
        ([explicit_dtor_ok], [dispatch.is_vdtor]): the function of the
        destructor is the destructor of a base subobject. Here
        [wp_destroy_vstruct] destroys the complete object; it asks for
        [completeR], so a base subobject, or an object whose constructor still
        runs, is not destroyed this way. *)
    Definition dtor_complete_invoke (ct : dispatch_type) (cls : globname)
        : ptr -> list ptr -> (ptr -> epred) -> mpred :=
      fun this args K =>
        let destroy md pd :=
          match tu.(types) !! md with
          | Some (Gvstruct vs) =>
              wp_destroy_vstruct tu md vs pd
                (Forall r : ptr, r |-> primR Tvoid 1$m Vvoid -* K r)
          | _ => UNSUPPORTED ("destructor call: not a class with virtual bases", md)
          end in
        match args, ct with
        | [], Direct => destroy cls this
        | [], Virtual => with_complete_obj this cls destroy
        | _, _ => ERROR ("destructor call: arguments or dispatch", ct)
        end%I.

    Lemma vbase_invoke_frame arrow e0 vty nv cls inv p ps (Q Q' : ptr -> epred) :
      (forall p ps (Q Q' : ptr -> epred), (Forall x, Q x -* Q' x) |-- inv p ps Q -* inv p ps Q') ->
      (Forall x, Q x -* Q' x) |--
        vbase_invoke arrow e0 vty nv cls inv p ps Q -* vbase_invoke arrow e0 vty nv cls inv p ps Q'.
    Proof.
      intros Hinv. rewrite /vbase_invoke. iIntros "F".
      repeat case_match; try by iIntros "$".
      all: iIntros "(%pvb & %path & %q & V & T & W)"; iExists pvb, path, q; iFrame "V T".
      all: iIntros "T"; iDestruct ("W" with "T") as "W"; iSplit;
        [by iDestruct "W" as "[$ _]" | iDestruct "W" as "[_ W]"; iApply (Hinv with "F W")].
    Qed.

    (** * Operator Calls
        These are calls (or member calls) that are written as operators
        and therefore have (potentially) different order-of-evaluation
        than regular function or member calls.
     *)
    Definition wp_operator_call (oo : OverloadableOperator) (oi : operator_impl) (es : list Expr) Q :=
      [| tu ⊧ resolve |] -*
      match oi with
      | operator_impl.Func f fty =>
          let fty := normalize_type fty in
          match args_for <$> as_function fty with
          | Some targs =>
            letI* fps, vs, ifree, free := wp_args (evaluation_order.order_of (language_version tu) oo) [] targs es in
            |> wp_fptr fty (_global f) vs (fun v => interp ifree $ Q v free)
          | None => False
          end
       | operator_impl.MFunc fn ct fty =>
           match ct with
           | Static =>
               let fty := normalize_type fty in
               match es, args_for <$> as_function fty with
               | eobj :: es, Some targs =>
                   let eval_obj : wp.M ptr :=
                     fun K => wp_discard eobj (fun free => K invalid_ptr free)
                   in
                   letI* _fps, vs, ifree, free := wp_args (evaluation_order.order_of (language_version tu) oo) [eval_obj] targs es in
                   |> wp_fptr fty (_global fn) vs (fun v => interp ifree $ Q v free)
               | _, _ => False
               end
           | Direct
           | Virtual =>
               match es with
               | eobj :: es =>
                   (* as for member calls ([wp_operand_member_call_vbase]): the
                      object expression of a virtual operator call can be an
                      implicit conversion to a virtual base ([class.cdtor]/4) *)
                   match receiver_shape_of ct eobj with
                   | RPlain =>
                       wp_mcall false (dispatch ct fty fn (type_of eobj)) (evaluation_order.order_of (language_version tu) oo) eobj fty es Q
                   | RVbase e0 vty nv =>
                       match receiver_class false (type_of eobj) with
                       | Some cls =>
                           wp_mcall false
                             (vbase_invoke false e0 vty nv cls (dispatch ct fty fn (type_of eobj)))
                             (evaluation_order.order_of (language_version tu) oo) e0 fty es Q
                       | None => ERROR ("operator call: receiver class", type_of eobj)
                       end
                   | RUnsupported => UNSUPPORTED ("operator call: implicit conversion of the receiver", eobj)
                   end
               | _ => False
               end
           end
      end%I.

    #[local] Arguments receiver_shape_of : simpl never.
    Lemma wp_operator_call_frame oo oi es Q Q' :
      (Forall p free, Q p free -* Q' p free) |-- wp_operator_call oo oi es Q -* wp_operator_call oo oi es Q'.
    Proof.
      rewrite /wp_operator_call.
      iIntros "F X Y".
      iSpecialize ("X" with "Y"); iRevert "X".
      destruct oi as [f fty | fn ct fty]; simpl.
      { repeat case_match; try iIntros "[]".
        iApply wp_args_frame; eauto.
        iIntros (????) "W !>"; iRevert "W".
        iApply wp_fptr_frame. iIntros (?); iApply interp_frame.
        iApply "F". }
      destruct ct; simpl.
      { destruct es as [|eobj es]; simpl; try iIntros "[]".
        destruct (receiver_shape_of Virtual eobj) as [|e0 vty nv|]; simpl; last by iIntros "$".
        - iApply (wp_mcall_frame with "F").
          iIntros (????) "F".
          by iApply dispatch_frame.
        - destruct (receiver_class false (type_of eobj)); simpl; last by iIntros "$".
          iApply (wp_mcall_frame with "F").
          iIntros (????) "F".
          iApply (vbase_invoke_frame with "F").
          intros. iIntros "F". by iApply dispatch_frame. }
      { destruct es as [|eobj es]; simpl; try iIntros "[]".
        iApply (wp_mcall_frame with "F").
        iIntros (????) "F".
        by iApply dispatch_frame. }
      { destruct es as [|eobj es]; simpl; try iIntros "[]".
        repeat case_match; try iIntros "[]".
        iApply wp_args_frame.
        { simpl. iSplitL; eauto. rewrite /wp.Mframe.
          iIntros (??) "X". iApply wp_discard_frame; first reflexivity.
          iIntros (?); iApply "X". }
        iIntros (????) "W !>"; iRevert "W".
        iApply wp_fptr_frame. iIntros (?); iApply interp_frame.
        iApply "F". }
    Qed.

    #[local] Notation zero_init_val := (zero_init_val tu).

    Lemma zero_init_val_is_scalar ty v : zero_init_val ty = Some v -> is_scalar_type ty = true.
    Proof.
      rewrite /zero_init_val/is_scalar_type/representation_type /=. destruct (drop_qualifiers ty) eqn:Hdrop => //; eauto.
    Qed.

    Lemma well_typed_zero_init_val (MOD : tu ⊧ resolve) : forall ty v,
        zero_init_val ty = Some v -> has_type_prop v ty.
    Proof.
      (* The definition under proof mentions [genv_abi]. *)
      have HAbi := GenvAbi_refl resolve.
      rewrite /zero_init_val/representation_type. intros.
      eapply has_type_prop_drop_qualifiers; revert H.
      destruct (drop_qualifiers ty) eqn:Heq; simpl; try inversion 1; subst.
      - apply has_nullptr_type.
      - apply/(has_int_type _ (HA:=GenvAbiFor_lookup _ _ _ HAbi)). rewrite /bitsize.bound.
        destruct sz, sgn; simpl; try destruct (abi.long_size (genv_abi resolve)); compute; intuition congruence.
      - apply has_type_prop_char_0.
      - eapply has_type_prop_enum.
        clear H1. revert H.
        rewrite /underlying_type/=.
        destruct (tu.(types) !! gn) eqn:Hglobal => /= //; rewrite Hglobal /= //.
        destruct g => /=//.
        intros. do 4 eexists; split; eauto; split; eauto.
        case_match; try congruence; inversion H; subst; simpl; split; try tauto.
        + apply has_nullptr_type.
        + apply/(has_int_type _ (HA:=GenvAbiFor_lookup _ _ _ HAbi)). rewrite /bitsize.bound; destruct sz,sgn; simpl;
          try destruct (abi.long_size (genv_abi resolve)); compute; intuition congruence.
        + apply has_type_prop_char_0.
        + apply has_type_prop_bool; eauto.
        + apply has_float_type.
        + eapply has_type_prop_nullptr; eauto.
      - apply has_type_prop_bool. eauto.
      - apply has_float_type.
      - eapply has_type_prop_nullptr; eauto.
    Qed.

    Lemma zero_init_val_erase_drop ty :
      zero_init_val (erase_qualifiers ty) = zero_init_val (drop_qualifiers ty).
    Proof. by induction ty. Qed.

    Definition type_of_ctor tu obj : option type :=
      match tu.(symbols) !! obj with
      | Some (Oconstructor ctor as v) => Some (type_of_value v)
      | _ => None
      end.

    (** [wp_array_init ety base es idx free Q] initializes the elements of
        the array at [base] starting at index [idx] with the initializers
        [es], accumulating the temporaries created by the initializers into
        [free] (the temporaries created so far), and passing all of them to
        [Q] at the end.

        NOTE: We nest the recursive calls to `wp_array_init` within the
        continuation of the `wp_initialize` statement to reflect the fact
        that the C++ Standard introduces sequence-points between all of
        the elements of an initializer list
        (c.f. http://eel.is/c++draft/dcl.init.list#4).

        Sequencing does not end the lifetime of temporaries, though: the
        temporaries created by an element's initializer live until the end
        of the enclosing full-expression (c.f.
        http://eel.is/c++draft/class.temporary#4), e.g. the whole
        init-declarator for <<int arr[2] = { f().x, g() };>>. We therefore
        thread the temporaries through to the continuation, exactly like
        [wp_each] does for aggregate class initialization, rather than
        destroying them (with [interp]) before evaluating the next element.
     *)
    Fixpoint wp_array_init (ety : type) (base : ptr) (es : list Expr) (idx : Z)
      (free : FreeTemps) (Q : FreeTemps -> mpred) : mpred :=
      match es with
      | nil =>
        Q free
      | e :: rest =>
         letI* free' := wp_initialize ety (base .[ erase_qualifiers ety ! idx ]) e in
         wp_array_init ety base rest (Z.succ idx) (free' >*> free) Q
      end.

    Lemma wp_array_init_frame ety base : forall es ix free Q Q',
      (Forall f, Q f -* Q' f)
      |-- wp_array_init ety base es ix free Q -*
          wp_array_init ety base es ix free Q'.
    Proof.
      induction es; simpl; intros; iIntros "X".
      { iIntros "A"; iApply "X"; iApply "A"; done. }
      { iApply wp_initialize_frame; [done|]. iIntros (?).
        by iApply IHes. }
    Qed.

    (** NOTE this assumes that the C++ abstract machine already owns the array
        that is being initialized, see [wp_init_initlist_array] *)
    Definition wp_array_init_fill (ety : type) (base : ptr) (es : list Expr) (f : option Expr) (sz : N)
               (Q : FreeTemps -> mpred) : mpred :=
      let len := N.of_nat (length es) in
      let Q free :=
          base |-> type_ptrR (Tarray (erase_qualifiers ety) sz) -* Q free
      in
      match (len ?= sz)%N with
      | Lt =>
          match f with
          | None => False
          | Some fill => wp_array_init ety base (fill_initlist sz es fill) 0 FreeTemps.id Q
          end
      | Eq => wp_array_init ety base es 0 FreeTemps.id Q
      (* <http://eel.is/c++draft/dcl.init.general#16.5>

         Programs which contain more initializer expressions than
         array-members are ill-formed.
       *)
      | Gt => False
      end.

    Lemma wp_array_init_fill_frame ety base es f sz Q Q' :
      (Forall f, Q f -* Q' f)
      |-- wp_array_init_fill ety base es f sz Q -*
          wp_array_init_fill ety base es f sz Q'.
    Proof.
      rewrite /wp_array_init_fill.
      case_match; eauto.
      { iIntros "H"; iApply wp_array_init_frame.
        iIntros (?) "A B"; iApply "H"; iApply "A"; done. }
      { case_match; eauto.
        iIntros "H".
        iApply wp_array_init_frame.
        iIntros (?) "A B"; iApply "H"; iApply "A"; done. }
    Qed.

    (** [is_array_of aty ety] checks that [aty] is a type representing an
        array of [ety].
     *)
    Definition is_array_of (aty ety : type) : Prop :=
      match aty with
      | Tincomplete_array ety' => ety = ety'
      | Tvariable_array ety' _ => ety = ety'
      | Tarray ety' _ => ety = ety'
      | _ => False
      end.

    Definition struct_inits (s : Struct) (es : list Expr) : option (list Initializer) :=
      let info :=
          map (fun b e => {| init_path := InitBase b.1
                        ; init_init := e |}) s.(s_bases) ++
          map (fun m e => {| init_path := InitField m.(mem_name)
                        ; init_init := e |}) s.(s_fields)
      in
      if bool_decide (length info = length es) then
        Some $ List.map (fun '(f,e) => f e) $ combine info es
      else None.

    (** Initializes the members [ps] of an object in order. [this] is that of
        their default member initializers ([default_init_this]). *)
    Fixpoint wp_each (this : option ptr) (ps : list (ptr * type * Expr)) (free : FreeTemps.t) (Q : FreeTemps.t -> epred) : mpred :=
      match ps with
      | nil => Q free
      | (p, t, e) :: ps =>
          let '(ρ', e') := elem_init ρ this e in
          let* free' := INITIALIZERS.wp_initialize tu ρ' t p e' in
          wp_each this ps (free' >*> free) Q
      end.

    (** Like [wp_each] for the bases of [cls], each followed by
        [wp_unsettle_identity], as in [wpi_bases]. *)
    Fixpoint wp_each_base (cls : globname) (this : ptr) (bs : list (globname * Expr))
        (free : FreeTemps.t) (Q : FreeTemps.t -> epred) : mpred :=
      match bs with
      | nil => Q free
      | (b, e) :: bs =>
          let* free' := wp_initialize (Tnamed b) (this ,, _base cls b) e in
          wp_unsettle_identity (this ,, _base cls b) tu b
            (wp_each_base cls this bs (free' >*> free) Q)
      end.

    (** A default member initializer can use the addresses of the object and of
        its members, for example for <<this->a>>, as in a constructor
        ([wp_struct_initializer_list]). Other lists do not get these facts: they
        stay in the context of a proof, one for each element of an array of
        structs, and can misdirect the automation for that array. *)
    Definition wp_struct_initlist (cls : globname) (s : Struct) (es : list Expr) (this : ptr)
      (Q : FreeTemps.t -> epred) : mpred :=
      (if bool_decide (length es = length s.(s_bases) + length s.(s_fields)) then
         (if existsb is_default_init es then
            this |-> svalid_members cls ((fun m => (m.(mem_name), m.(mem_type))) <$> s.(s_fields))
          else emp) -*
         let* free :=
           wp_each_base cls this ((fun '(b, e) => (b.1, e)) <$> combine s.(s_bases) es) FreeTemps.id in
         let* := wp_init_identity this tu cls in
         let* free :=
           wp_each (default_init_this cls this) ((fun '(m, e) => (this ., (Field cls m.(mem_name)), m.(mem_type), e)) <$> (combine s.(s_fields) $ skipn (length s.(s_bases)) es)) free in
         this |-> structR cls 1$m -* Q free
       else False)%I.


    (* The standard allows initializing unions in a variety of ways.
       See <https://eel.is/c++draft/dcl.init.aggr#5>. However, the cpp2v
       frontend desugars all of these to initialize exactly one element.
     *)
    Fixpoint find_member (fld : field_name.t) (ls : list Member) {struct ls} : option (nat * Member) :=
      match ls with
      | nil => None
      | m :: ms =>
          if bool_decide (m.(mem_name) = fld) then
            Some (0, m)
          else
            first S <$> find_member fld ms
      end.

    Definition wp_union_initlist (cls : globname) (u : decl.Union)
      (fld : field_name.t) (e : option Expr) (this : ptr)
      (Q : FreeTemps.t -> epred) : mpred :=
      match find_member fld u.(u_fields) with
      | None => False (* UNSUPPORTED *)
      | Some (n, m) =>
          let field_ptr : ptr := this ., (Field cls fld) in
          (* A default member initializer can use the address of the union. *)
          (if option.existsb is_default_init e then reference_to (Tnamed cls) this else emp) -*
          letI* free :=
            match e with
            | Some init =>
                let '(ρ', init') := elem_init ρ (default_init_this cls this) init in
                INITIALIZERS.wp_initialize tu ρ' m.(mem_type) field_ptr init'
            | None => default_initialize tu m.(mem_type) field_ptr
            end
          in
          this |-> unionR cls 1$m (Some n) -* Q free
      end%I.

    (** [wp_operands es Q] evaluates the operands [es] from left to right and
        gives [Q] their values and their temporaries. The temporaries of a
        later operand are destroyed first.

        The elements of a braced-init-list are sequenced in this order
        (<https://eel.is/c++draft/dcl.init.list#4>), and their temporaries live
        until the end of the full-expression, as in [wp_array_init]. *)
    Fixpoint wp_operands (es : list Expr) (Q : list val -> FreeTemps -> mpred) : mpred :=
      match es with
      | nil => Q nil FreeTemps.id
      | e :: es =>
          letI* v, free := wp_operand e in
          wp_operands es (fun vs free' => Q (v :: vs) (free' >*> free))
      end.

    Lemma wp_operands_frame es : forall Q Q',
      (Forall vs f, Q vs f -* Q' vs f)
      |-- wp_operands es Q -* wp_operands es Q'.
    Proof.
      induction es; simpl; intros; iIntros "X".
      { iIntros "A"; iApply "X"; iApply "A". }
      { iApply wp_operand_frame; [done|]. iIntros (??).
        iApply IHes. iIntros (??). iApply "X". }
    Qed.

    (** [is_plain_class cls] holds when [tu] gives [cls] a size and no
        virtual bases: a struct, a union, or an opaque record. Clients use
        [wp_init_constructor_plain] and
        [wp_init_inherited_constructor_plain], which decide the class kind
        from [tu] rather than from the [genv]. *)
    Definition is_plain_class (cls : globname) : bool :=
      match tu.(types) !! cls with
      | Some (Gstruct _ | Gunion _ | Gopaque _) => true
      | _ => false
      end.

  End with_resolve.

  Section with_resolve__arrayloop.
    Context `{Σ : cpp_logic} {σ : genv}.
    Variable (tu : translation_unit).

    #[local] Notation interp := (interp tu).

    (* The following loop is essentially the following:
       recursion of `sz`:
       ```
       Fixpoint _arrayloop_init
                (ρ : region) (level : N)
                (targetp : ptr) (init : Expr)
                (ty : type) (Q : FreeTemps -> epred)
                (sz : nat) (idx : N)
                {struct sz}
         : mpred :=
         let loop_index := _local ρ (loop_index level) in
         match sz with
         | O => Q emp
         | S sz' =>
           _at loop_index (primR (abi.size_t_type tu.(abi)) (1/2) idx) -*
           wp_init ρ ty (Vptr $ _offset_ptr targetp $ o_sub resolve ty idx) init
                   (fun free => free **
                      _at loop_index (primR (abi.size_t_type tu.(abi)) (1/2) idx) **
                      _arrayloop_init level sz' ρ (S idx) targetp init ty Q)
         end%I.
       ```

       We use `N.peano_rect` to avoid potentially building a large natural number.
     *)
    Definition _arrayloop_init
               (ρ : region) (level : N)
               (targetp : ptr) (init : Expr)
               (ty : type) (Q : epred)
               (* The arguments above this comment are constant throughout the recursion.

                  The arguments below this line will change during the recursion.
                *)
               (sz : N) (idx : N)
      : mpred :=
      let loop_index := _local ρ (localname.arrayloop_index level) in
      N.peano_rect (fun _ : N => N -> mpred)
                   (fun _ => Q)
                   (fun _ rest idx =>
                      (* NOTE The abstract machine only provides 1/2 of the ownership
                           to the program to make it read-only.
                         NOTE that no "correct" program will ever modify this variable
                           anyways. *)
                      loop_index |-> primR (abi.size_t_type tu.(abi)) 1$c idx -*
                      wp_initialize tu ρ ty (targetp .[ erase_qualifiers ty ! idx ]) init
                              (fun free => interp free $
                                 loop_index |-> primR (abi.size_t_type tu.(abi)) 1$c idx **
                                 rest (N.succ idx))) sz idx.

    (** ** The GNU operator <<common ?: el>> ([Eif2])

        Clang evaluates the common operand one time and gives the result to an
        <<OpaqueValueExpr>>, which cpp2v prints as [Eopaque_ref n]. This node has
        the type and the value category of the common operand. The test and the
        result of <<common ?: el>> refer to it.

        [wp_cond2_common tu ρ common Q] evaluates the common operand. [Q] gets
        the pointer that the rules bind to [localname.opaque n]:

        - A glvalue operand (<<i ?: j>>, <<f() ?: j>> with <<int &f()>>) is the
          object itself. There is no copy and no temporary: <<(i ?: j) = 1>>
          writes to <<i>>. [wp_init_arrayloop_init] does the same.
        - A prvalue operand of value type (<<i ?: 3>>, where Clang puts a [Cl2r]
          around <<i>>) goes into a temporary, as for [Ematerialize_temp]. The
          temporary has the type of the operand, which can differ from the type
          of the result (<<int f(); f() ?: 2.5>>). [FreeTemps] destroys it at the
          type of the operand. The program cannot observe the address of the
          temporary, because each prvalue [Eopaque_ref] only reads its value
          ([wp_operand_opaque_ref]).
        - A prvalue operand of class type has no rule. Clang materializes such an
          operand first, thus the common operand is an xvalue
          ([Ematerialize_temp]).

        The operator is an extension, and Clang and GCC do not always agree about
        its type and value category. cpp2v prints [Eif2] only where they agree
        (<<compilersDisagree>> in <<PrintExpr.cpp>>).

        The rule that initializes an object ([wp_init_condition2]) has a second
        pointer, for that object. *)
    Definition wp_cond2_common (tu : translation_unit) (ρ : region) (common : Expr)
        (Q : ptr -> FreeTemps -> mpred) : mpred :=
      match valcat_of common with
      | Prvalue =>
          if is_value_type (type_of common)
          then wp_xval tu ρ (Ematerialize_temp common Xvalue) Q
          else ERROR ("Eif2: prvalue common operand without a value type", common)
      | _ => wp_glval tu ρ common Q
      end.

    (* This is here, rather than being next to [Eif] because the evaluation
       requires extending the region (for the common operand)
       NOTE that the clang documentation states that the 'else' branch is defined in
       terms of the opaque value, but, it does not seem possible for the opaque value to
       be used in this expression.
     *)
    Definition wp_cond2 {T} (wp : translation_unit -> region -> Expr -> (T -> FreeTemps.t -> epred) -> mpred) : Prop :=
      forall tu ρ n ty common tst th el (Q : T -> FreeTemps -> mpred),
        wp_cond2_common tu ρ common (fun p free =>
           let ρ' := Rbind (localname.opaque n) p ρ in
           wp_test tu ρ' tst (fun c free'' =>
             let free := (free'' >*> free)%free in
             if c
             then wp tu ρ' th (fun v free' => Q v (free' >*> free))
             else wp tu ρ' el (fun v free' => Q v (free' >*> free))))
        |-- wp tu ρ (Eif2 n common tst th el ty) Q.

  End with_resolve__arrayloop.
End EXPR_DEFS.

(** [EXPR_RULES] has the axioms of [Expr] and the lemmas that use them. *)
Module Type EXPR_RULES
    (Import WPE : WPE_SIG)
    (Import CONST : CONST_SIG)
    (Import DESTROY : DESTROY_F WPE CONST)
    (Import INITIALIZERS : INITIALIZERS_F WPE CONST DESTROY)
    (Import CALL : CALL_F WPE CONST DESTROY INITIALIZERS)
    (Import D : EXPR_DEFS WPE CONST DESTROY INITIALIZERS CALL).
  (* Needed for [Unfold wp_test] *)
  #[local] Arguments wp_test [_ _ _ _] _ _ _.
  #[local] Open Scope free_scope.

  (**
   * Weakest pre-condition for expressions

     NOTE It is important that these rules are sound, but less important that
     they are complete. When in doubt, we err on the side of caution and under-specify
     the behavior of various constructs.

     If you run into code that requires addditional semantic specification, please file
     an issue.

     NOTE Since [wp_operand] can be used to prove [wp_init] but not vice-versa, we
          use [wp_operand] to specify the semantics of any expression that is guaranteed
          to return a primitive.
   *)

  Section with_resolve.
    Context `{Σ : cpp_logic} {resolve:genv}.
    Variables (tu : translation_unit) (ρ : region).

    #[local] Notation wp_lval := (wp_lval tu ρ).
    #[local] Notation wp_xval := (wp_xval tu ρ).
    #[local] Notation wp_init := (wp_init tu ρ).
    #[local] Notation wp_operand := (wp_operand tu ρ).
    #[local] Notation wp_initialize := (wp_initialize tu ρ).
    #[local] Notation wp_test := (wp_test tu ρ).
    #[local] Notation wp_discard := (wp_discard tu ρ).
    #[local] Notation wp_glval := (wp_glval tu ρ).
    #[local] Notation wp_args := (wp_args tu ρ).
    #[local] Notation interp := (interp tu).

    #[local] Notation size_of := (@size_of resolve) (only parsing).

    #[local] Notation read_arrow := (read_arrow tu ρ).
    #[local] Notation wp_ignore_obj := (wp_ignore_obj tu ρ).
    #[local] Notation wp_ptr := (wp_ptr tu ρ).
    #[local] Notation wp_int := (wp_int tu ρ).
    #[local] Notation pre_op := (pre_op tu ρ).
    #[local] Notation post_op := (post_op tu ρ).
    #[local] Notation wp_cond := (wp_cond tu ρ).
    #[local] Notation wp_call := (wp_call tu ρ).
    #[local] Notation wp_mcall := (wp_mcall tu ρ).
    #[local] Notation explicit_dtor_ok := (explicit_dtor_ok tu).
    #[local] Notation dtor_complete_invoke := (dtor_complete_invoke tu).
    #[local] Notation wp_operator_call := (wp_operator_call tu ρ).
    #[local] Notation wp_array_init_fill := (wp_array_init_fill tu ρ).
    #[local] Notation wp_struct_initlist := (wp_struct_initlist tu ρ).
    #[local] Notation wp_union_initlist := (wp_union_initlist tu ρ).

    (* enumeration constants are prvalues *)
    Axiom wp_operand_enum_const : forall gn id e Q,
      (**
      TODO (FM-4393): The type <<t>> in <<Gconstant t>> now redundant.
      *)
      tu.(types) !! Nenum_const gn id = Some (Gconstant (Tenum gn) (Some e)) ->
          (* evaluation of the expression does not get access to
             local variables, so it gets [Remp] rather than [ρ].
             In addition, the evaluation is done at compile-time, so we clean
             up the temporaries eagerly. *)
          WPE.wp_operand tu (Remp None None (Tenum gn)) e (fun v frees => interp frees $ Q v FreeTemps.id)
      |-- wp_operand (Eenum_const gn id) Q.

    (* integer literals are prvalues *)
    Axiom wp_operand_int : forall n ty Q,
      [! has_type_prop (Vint n) (drop_qualifiers ty) !] //\\ Q (Vint n) FreeTemps.id
      |-- wp_operand (Eint n ty) Q.

    (* NOTE: character literals represented in the AST as 32-bit unsigned integers
             (with the Coq type [N]). We assume that the AST is well-typed so the
             value here will be well-typed according to the character type.
     *)
    Axiom wp_operand_char : forall c cty Q,
          Q (Vchar c) FreeTemps.id
      |-- wp_operand (Echar c (Tchar_ cty)) Q.

    (* boolean literals are prvalues *)
    Axiom wp_operand_bool : forall (b : bool) Q,
          Q (Vbool b) FreeTemps.id
      |-- wp_operand (Ebool b) Q.

    (* floating-point literals are prvalues *)
    Axiom wp_operand_float : forall f (v : float_type.car f) Q,
          Q (Vfloat f v) FreeTemps.id
      |-- wp_operand (Efloat f v) Q.

    (** * String Literals

        The standard states <https://eel.is/c++draft/lex.string#9>:

            | Evaluating a string-literal results in a string literal object with
            | static storage duration ([basic.stc]). Whether all string-literals
            | are distinct (that is, are stored in nonoverlapping objects) and whether
            | successive evaluations of a string-literal yield the same or a different
            | object is unspecified.
            |
            | [Note 4: The effect of attempting to modify a string literal object is
            | undefined. — end note]

        which means the C++ abstract machine manages ownership of string literals
        during its lifetime, handing out read-access to the underlying memory when
        necessary - in an implementation-defined way.

        We treat this in our logic by granting a pair of resources
        each time a string literal is evaluated:

        1. a read-only (fraction < 1) of memory containing the string, and
        2. a destroyer which can be used to give the values back to
           the abstract machine.

        Note that the pointer `p` is universally quantified. This follows
        the standard which does *not* guarantee that successive evaluations
        of the same string literal will return the same pointer
        (in practice, this generally only occurs when there are multiple
         translation units involved).

        Note that the fancy update is necessary to support a model where
        the string pool is maintained within an invariant of the abstract
        machine.
     *)
    Axiom wp_lval_string : forall chars ct Q,
          (Forall (p : ptr) (q : Qp),
            p |-> string_bytesR ct q$c chars -*
            □ (Forall q', (p |-> string_bytesR ct q'$c chars ={⊤}=∗ emp)) -*
            Q p FreeTemps.id)
      |-- wp_lval (Estring chars (Tchar_ ct)) Q.

    (* Most string literals contain characters, but <<unsigned char>> and
       <<signed char>> are integral types and are therefore represented
       using [Vint].

       For character literals, Clang inserts an explicit cast, i.e. [Cintegral ..],
       but for string literals that cast is implicit.

       The character type [lit_ct] of the literal and the element type [ct]
       of the array must be equal up to qualifiers. cpp2v does not always
       print the qualifiers of the array in the literal:
       <<const char a[] = "x";>> gives [Estring "x" Tchar], but
       <<typedef const char cc; cc a[] = "x";>> gives
       [Estring "x" (Qconst Tchar)].
       Thus the rule takes the qualifiers from the array.
       Volatile elements are not supported.
     *)
    Axiom wp_init_string : forall (into : ptr) len chars ct lit_ct Q,
          erase_qualifiers lit_ct = erase_qualifiers ct ->
          (let (cv,ct) := decompose_type ct in
           if q_volatile cv then UNSUPPORTED "string literal initializes volatile array"
           else
           match fit_to_array len $ literal_string.to_list_N chars , char_literal ct with
           | Some values , Some to_val =>
               let q := cQp.mk (q_const cv) 1 in
               ([∗list] i ↦ n ∈ values,
                 into .[ ct ! i ] |-> primR ct q (to_val n)) -*
               into |-> type_ptrR (Tarray ct len) -*
               Q FreeTemps.id
           | _ , _ => False
           end)
      |-- wp_init (Tarray ct len) into (Estring chars lit_ct) Q.

    (* `this` is a prvalue *)
    Axiom wp_operand_this : forall ty Q,
          valid_ptr (_this ρ) ** Q (Vptr $ _this ρ) FreeTemps.id
      |-- wp_operand (Ethis ty) Q.

    (* variables and global object references are lvalues *)
    Axiom wp_lval_var : forall ty x Q,
          read_decl (_local ρ x) ty (fun p => Q p FreeTemps.id)
      |-- wp_lval (Evar x ty) Q.
    Axiom wp_lval_global : forall ty x Q,
          read_decl (_global x) ty (fun p => Q p FreeTemps.id)
      |-- wp_lval (Eglobal x ty) Q.

    (* [Eglobal_member (Nscoped cls nm)] represents a member pointer
       on class [cls] to member [nm]. It is always a pr-value.
     *)
    Axiom wp_operand_global_member : forall ty cls nm Q,
          Q (Vmember_ptr cls $ Some nm) FreeTemps.id
      |-- wp_operand (Eglobal_member (Nscoped cls nm) ty) Q.

    (* [Emember a f mut ty] is an lvalue by default except when
     * - where [m] is a member enumerator or a non-static member function, or
     * - where [a] is an rvalue and [m] is a non-static data member of non-reference type
     *)
    Axiom wp_lval_member : forall arrow ty a m mut vc cv nm Q,
        arrow_aggregate_type arrow (decltype_of_expr a) = Some (vc, cv, nm) ->
          (letI* base, free := read_arrow arrow a in
          letI* p := read_decl (base ,, _field (Field nm m)) ty in
          Q p free)
      |-- wp_lval (Emember arrow a m mut ty) Q.

    (* [Emember a m mut ty] is an xvalue if
     * - [a] is an rvalue and [m] is a non-static data member of non-reference type
     *)
    Axiom wp_xval_member : forall ty a m mut cv nm Q,
        arrow_aggregate_type false (decltype_of_expr a) = Some (Xvalue, cv, nm) ->
          match decltype.to_valcat ty with
          | Prvalue =>
            letI* base, free := wp_xval a in
            letI* p := read_decl (base ,, _field (Field nm m)) ty in
            Q p free
          | _ => False
          end
      |-- wp_xval (Emember false a m mut ty) Q.
    (* <<e->f>> is never an xvalue because <<e>> must be a pointer *)

    Axiom wp_operand_member_ignore : forall arrow obj e Q,
            (letI* free1 := wp_ignore_obj arrow obj in
             letI* v , free2 := wp_operand e in
             Q v (free2 >*> free1))
        |-- wp_operand (Emember_ignore arrow obj e) Q.

    Axiom wp_lval_member_ignore : forall arrow obj e Q,
        (letI* free1 := wp_ignore_obj arrow obj in
         letI* p , free2 := wp_lval e in
         Q p (free2 >*> free1))
     |-- wp_lval (Emember_ignore arrow obj e) Q.

    Axiom wp_xval_member_ignore : forall arrow obj e Q,
        (letI* free1 := wp_ignore_obj arrow obj in
         letI* p , free2 := wp_lval e in
         Q p (free2 >*> free1))
    |-- wp_xval (Emember_ignore arrow obj e) Q.

    (** *** Subscripting
        The BRiCk semantics *directly* supports subscripting on array types in
        order to make value category computation composable. Because of this,
        the "pointer" arguments to [Esubscript] can be any of:
        - a pointer (of value category Prvalue)
        - any array type (of value category GLvalue)
     *)

    (* [Esubscript e i _] when one operand is an array lvalue or pointer.
     * Technically, [vc] is not permitted to be [Xvalue] in this rule.
     *)
    Axiom wp_lval_subscript : forall e side vc i t Q,
      subscript_scheme e i = Some (side, vc, t) ->
      (let ooe := evaluation_order.order_of (language_version tu) OOSubscript in
       if side then
         let* '(base, idx), free := eval2 ooe (wp_ptr vc e) (wp_int i) in
         let addr := base .[ erase_qualifiers t ! idx ] in
         reference_to t addr ** Q addr free
       else
         let* '(idx, base), free := eval2 ooe (wp_int e) (wp_ptr vc i) in
         let addr := base .[ erase_qualifiers t ! idx ] in
         reference_to t addr ** Q addr free)
      |-- wp_lval (Esubscript e i t) Q.

    (* [Esubscript e i _] when one operand is an array xvalue
     *)
    Axiom wp_xval_subscript : forall e side i t Q,
        subscript_scheme e i = Some (side, Xvalue, t) ->
        (let ooe := evaluation_order.order_of (language_version tu) OOSubscript in
           if side then
           let* '(base, idx), free := eval2 ooe (wp_xval e) (wp_int i) in
           let addr := base .[ erase_qualifiers t ! idx ] in
           reference_to t addr ** Q addr free
         else
           let* '(idx, base), free := eval2 ooe (wp_int e) (wp_xval i) in
           let addr := base .[ erase_qualifiers t ! idx ] in
           reference_to t addr ** Q addr free)
      |-- wp_xval (Esubscript e i t) Q.

    (** * Unary Operators
     *)

    (** The `*` operator is an lvalue, but this does not perform an access yet
        (see [wp_operand_cast_l2r] instead).

        We check pointer [p] is strictly valid and aligned.
        The standard says (<https://eel.is/c++draft/expr.unary.op#1>?):

        > The unary * operator performs indirection: the expression to which it is applied
        > shall be a pointer to an object type, or a pointer to a function type and the
        > result is an lvalue referring to the object or function to which the expression
        > points. If the type of the expression is “pointer to T”, the type of the result
        > is “T”.

        "The object or function" means we must require at least strict validity
        (to exclude null and past-the-end pointers).
        We don't ask for [type_ptrR]: that would (unnecessarily?) forbid code like:
        <<
        struct A { int x; int *y{&*x}; };
        >>
     *)
    Axiom wp_lval_deref : forall ty e Q,
        wp_operand e (fun v free =>
                      match v with
                      | Vptr p =>
                        (* This side-condition is not redundant for [&*p].
                           [aligned_ofR] should be implied by the fact
                           that the pointer [v] is well typed. *)
                        reference_to (erase_qualifiers ty) p **
                        Q p free
                      | _ => False
                      end)
        |-- wp_lval (Ederef e ty) Q.

    (** the `&` operator

        https://eel.is/c++draft/expr.unary.op#3
     *)
    Axiom wp_operand_addrof : forall e Q,
            wp_lval e (fun p free => Q (Vptr p) free)
        |-- wp_operand (Eaddrof e) Q.

    (** "pure" unary operators on primitives, e.g. `-`, `!`, etc.

        NOTE this rule assumes that [eval_unop] is deterministic, but for the
        bits of a NaN: the prover gives one result [v'], and the postcondition
        must hold for each value [v''] that the program can give then
        ([float_result]).
     *)
    Axiom wp_operand_unop : forall o e ty Q,
        wp_operand e (fun v free => (* todo: rval? *)
          Exists v',
          [| eval_unop tu o (drop_qualifiers (type_of e)) (drop_qualifiers ty) v v' |] **
          Forall v'', [| float_result v' v'' |] -* Q v'' free)
        |-- wp_operand (Eunop o e ty) Q.

    (** `++e`
        https://eel.is/c++draft/expr.pre.incr#1
     *)
    Axiom wp_lval_preinc : forall e ty Q,
        pre_op Badd ty e Q |-- wp_lval (Epreinc e ty) Q.

    (** `--e`
        https://eel.is/c++draft/expr.pre.incr#2
     *)
    Axiom wp_lval_predec : forall e ty Q,
        pre_op Bsub ty e Q |-- wp_lval (Epredec e ty) Q.

    (** `e++`
        https://eel.is/c++draft/expr.post.incr#1
     *)
    Axiom wp_operand_postinc : forall e ty Q,
        post_op Badd ty e Q |-- wp_operand (Epostinc e ty) Q.

    (** `e--`
        https://eel.is/c++draft/expr.post.incr#2
     *)
    Axiom wp_operand_postdec : forall e ty Q,
        post_op Bsub ty e Q |-- wp_operand (Epostdec e ty) Q.

    (** * Binary Operators *)
    (* NOTE the following axioms assume that [eval_binop] is deterministic, but
       for the bits of a NaN: the prover gives one result [v'], and the
       postcondition must hold for each value [v''] that the program can give
       then ([float_result]). *)
    Axiom wp_operand_binop : forall o oo e1 e2 ty Q,
        to_operator o = Some oo ->
        (let ooe := evaluation_order.order_of (language_version tu) oo in
         letI* '(v1,v2), free := eval2 ooe (wp_operand e1) (wp_operand e2) in
          Exists v',
            (eval_binop tu o
                (drop_qualifiers (type_of e1)) (drop_qualifiers (type_of e2))
                (drop_qualifiers ty) v1 v2 v' ** True) //\\
            Forall v'', [| float_result v' v'' |] -* Q v'' free)
        |-- wp_operand (Ebinop o e1 e2 ty) Q.

    Axiom wp_init_binop_spaceship : forall e1 e2 ty (addr : ptr) Q,
      let te1 := drop_qualifiers (type_of e1) in
      (* TODO: move this to the typechecker? *)
      te1 = drop_qualifiers (type_of e2) ->
      (match (decompose_type ty).2 with
      | Tnamed cls =>
        letI* '(v1, v2), free := eval2 (evaluation_order.order_of (language_version tu) OOSpaceship)
          (wp_operand e1) (wp_operand e2) in
        match cmp_res_name te1 v1 v2 with
        | None => False
        | Some res_name =>
          let ctor := cls .:: Nctor [Tref $ Tconst $ Tnamed cls] in
          let arg := Eglobal (cls .:: Nid res_name) (Tconst (Tnamed cls)) in
          [| decltype.of_expr (Econstructor ctor [arg] ty) = Some ty |] ∗
          wp_init ty addr
            (Econstructor ctor [arg] ty)
            (fun free' => Q (free' >*> free))
        end
      | _ => False
      end%I)
    |-- wp_init ty addr (Ebinop Bcmp e1 e2 ty) Q.

    (* NOTE the right operand is sequenced before the left operand since
       P0145R3 (C++17).
     *)
    Axiom wp_lval_assign : forall ty l r Q,
        (letI* '(la, rv), free :=
           eval2 (evaluation_order.order_of (language_version tu) OOEqual) (wp_lval l) (wp_operand r) in
            la |-> anyR (erase_qualifiers ty) 1$m **
           (la |-> tptstoR (erase_qualifiers ty) 1$m rv -* Q la free))
        |-- wp_lval (Eassign l r ty) Q.

    (** The computation of a compound assignment to an under-aligned object
        ([Trealigned n t]) happens at its underlying type [t] ([unrealign_head]);
        the object is accessed at its own type.

        Each conversion, and the operation, can give a NaN whose bits are not
        specified. Each later one that has a floating-point result then gives a
        NaN too. Thus it is sufficient to use [float_result] for the stored
        value. *)
    Axiom wp_lval_bop_assign : forall ty o oo l r Q,
            to_operator_equal o = Some oo ->
            match convert_type_op tu o (unrealign_head (type_of l)) (type_of r) with
            | Some (tl, tr, resultT) =>
              letI* '(la, rv), free :=
                eval2 (evaluation_order.order_of (language_version tu) oo) (wp_lval l) (wp_operand r) in
              Exists lv clv resv storedv,
                    ((* cast and perform the computation *)
                      [| convert tu (unrealign_head (type_of l)) tl lv clv |] **
                      [| (* ensured by the AST *) tr = type_of r |] **
                      eval_binop tu o tl tr resultT clv rv resv **
                        (* convert the value back to the target type so it can be stored *)
                        [| convert tu resultT (unrealign_head ty) resv storedv |] ** True) //\\
                    (Forall storedv', [| float_result storedv storedv' |] -*
                     la |-> primR (erase_qualifiers ty) 1$m lv **
                      (la |-> primR (erase_qualifiers ty) 1$m storedv' -* Q la free))
            | _ => False%I
            end
        |-- wp_lval (Eassign_op o l r ty) Q.

    (** The comma operator can be both an lvalue and a prvalue
        depending on what the second expression is.

        `a, b` runs `a`, discards the value (but does not clean it up yet),
        then runs `b`. the value (and temporaries) of `a` are destroyed
        after `b` completes (usually at the end of the statement).
     *)
    Axiom wp_lval_comma : forall e1 e2 Q,
        wp_discard e1 (fun free1 => wp_lval e2 (fun val free2 => Q val (free2 >*> free1)))
        |-- wp_lval (Ecomma e1 e2) Q.

    Axiom wp_xval_comma : forall e1 e2 Q,
        wp_discard e1 (fun free1 => wp_xval e2 (fun val free2 => Q val (free2 >*> free1)))
        |-- wp_xval (Ecomma e1 e2) Q.

    Axiom wp_operand_comma : forall e1 e2 Q,
        wp_discard e1 (fun free1 => wp_operand e2 (fun val free2 => Q val (free2 >*> free1)))
        |-- wp_operand (Ecomma e1 e2) Q.

    Axiom wp_init_comma : forall ty p e1 e2 Q,
        wp_discard e1 (fun free1 => wp_init ty p e2 (fun free2 => Q (free2 >*> free1)))
        |-- wp_init ty p (Ecomma e1 e2) Q.

    (** short-circuting operators *)
    Axiom wp_operand_seqand : forall e1 e2 Q,
        Unfold WPE.wp_test (wp_test e1 (fun c free1 =>
        (* ^ note: technically an rvalue, but it must be a primitive,
           otherwise there will be an implicit cast to bool, to it is
           always an rvalue *)
           if c
           then wp_test e2 (fun c free2 => (* see comment above *)
                              Q (Vbool c) (free2 >*> free1))
           else Q (Vbool c) free1))
        |-- wp_operand (Eseqand e1 e2) Q.

    Axiom wp_operand_seqor : forall e1 e2 Q,
        Unfold WPE.wp_test (wp_test e1 (fun c free1 =>
        (* ^ note: technically an rvalue, but it must be a primitive,
           otherwise there will be an implicit cast to bool, to it is
           always an rvalue *)
           if c
           then Q (Vbool c) free1
           else wp_test e2 (fun c free2 => (* see comment above *)
                              Q (Vbool c) (free2 >*> free1))))
        |-- wp_operand (Eseqor e1 e2) Q.

    (** * Casts
        Casts apply exclusively to primitive types, all other casts in C++
        are represented as overloaded functions.
     *)

    (** [Cl2r] represents reads of locations.
    This counts as an _access_, so it must happen at one of the types listed in
    https://eel.is/c++draft/basic.lval#11.
    *)
    Axiom wp_operand_cast_l2r : forall e Q,
        (
          letI* a, free := wp_glval e in
          Exists v,
          (Exists q, a |-> initializedR (erase_qualifiers $ type_of e) q v ** True) //\\
          Q v free
        ) |-- wp_operand (Ecast Cl2r e) Q.

    Lemma wp_operand_cast_l2r_prim e Q :
        (
          letI* a, free := wp_glval e in
          Exists v,
          (Exists q, a |-> primR (erase_qualifiers $ type_of e) q v ** True) //\\
          Q v free
        ) |-- wp_operand (Ecast Cl2r e) Q.
    Proof.
      intros. rewrite -wp_operand_cast_l2r. iIntros "wp".
      iApply (wp_glval_wand with "wp"). iIntros (p f) "?".
      iStopProof. f_equiv; intro. f_equiv. f_equiv; intro.
      f_equiv. rewrite _at_primR _at_initializedR.
      iIntros "(_ & $ & $)".
    Qed.

    Lemma wp_operand_cast_l2r_raw : forall (e : Expr) Q,
        type_of e = Tuchar ->
        (letI* a, free := wp_glval e in
         Exists r,
         (Exists q, a |-> rawR q r ** True) //\\ Q (Vraw r) free)
      |-- wp_operand (Ecast Cl2r e) Q.
    Proof.
      intros. rewrite -wp_operand_cast_l2r /=. iIntros "wp".
      iApply (wp_glval_wand with "wp"). iIntros (p f) "(%r & H)".
      iExists (Vraw r). rewrite H.
      iStopProof. f_equiv. f_equiv; intro. f_equiv.
      iIntros "X".
      iDestruct (observe (has_type _ _) with "X" ) as "#?".
      rewrite rawR.unlock initializedR.unlock _at_sep _at_pureR /=.
      iFrame "∗#".
    Qed.

    (** No-op casts [Cnoop] are casts that only affect the type and not the value.
        Clang states that these casts are only used for adding and removing [const].
     *)

    (* When <<const>>ness changes in an initialization expression, it changes the
       <<const>>ness of the object that is being initialized. *)
    Axiom wp_init_cast_noop : forall ty e p Q,
        (let from := type_of e in
        match classify_cast from ty with
        | Some cst =>
            wp_init from p e (fun fr =>
              match cst with
              | AddConst ty => wp_make_const tu p ty (Q fr)
              | RemoveConst ty => wp_make_mutable tu p ty (Q fr)
              | Nothing => Q fr
              end)
        | None => UNSUPPORTED (unsupported_init_noop_cast e from ty)
        end)
      |-- wp_init ty p (Ecast (Cnoop ty) e) Q.
    Axiom wp_operand_cast_noop : forall ty e Q,
            wp_operand e (fun v free => has_type v ty ** Q v free)
        |-- wp_operand (Ecast (Cnoop ty) e) Q.

    Axiom wp_lval_cast_noop : forall ty e Q,
          (letI* p, free := wp_glval e in
           reference_to ty p ** Q p free)
      |-- wp_lval (Ecast (Cnoop $ Tref ty) e) Q.

    Axiom wp_xval_cast_noop : forall ty e Q,
          (letI* p, free := wp_glval e in
           reference_to ty p ** Q p free)
      |-- wp_xval (Ecast (Cnoop $ Trv_ref ty) e) Q.

    Axiom wp_operand_cast_int2bool : forall e Q,
         (letI* v, free := wp_operand e in
          match v with
          | Vint n => Q (Vbool (bool_decide (n <> 0))) free
          | Vchar n => Q (Vbool (bool_decide (n <> 0)%N)) free
          | _ => ERROR (int2bool_not_num v)
          end)
      |-- wp_operand (Ecast Cint2bool e) Q.

    Axiom wp_operand_cast_ptr2bool : forall e Q,
         (letI* v, free := wp_operand e in
          match v with
          | Vptr p => Q (Vbool (bool_decide (p <> nullptr))) free
          | _ => ERROR (ptr2bool_not_ptr v)
          end)
      |-- wp_operand (Ecast Cptr2bool e) Q.

    (** [Cfun2ptr] is a cast from a function to a pointer.

       Note that C and C++ classify function names differently:
       - in C, function names are Rvalues, and
       - in C++, function names are Lvalues

       We cannot write a rule for C functions without extending our
       treatment of value categories to account for this difference.
     *)
    Axiom wp_operand_cast_fun2ptr_cpp : forall e Q,
            wp_lval e (fun v => Q (Vptr v))
        |-- wp_operand (Ecast Cfun2ptr e) Q.

    (** [Cbuiltin2fun] is a cast from a builtin to a pointer.
     *)
    Axiom wp_operand_cast_builtin2fun_cpp : forall cc ar ret args g Q,
        let ty := Tfunction $ FunctionType (ft_cc:=cc) (ft_arity:=ar) ret args in
        let e := Eglobal g ty in
            wp_lval e (fun v => Q (Vptr v))
        |-- wp_operand (Ecast (Cbuiltin2fun $ Tptr ty) e) Q.

    (** Known places that bitcasts occur
        - casting between <<void*>> and <<T*>> for some <<T>>.
     *)
    Axiom wp_operand_cast_bitcast : forall e ty Q,
           (letI* v, free := wp_operand e in
             has_type v ty ** Q v free)
        |-- wp_operand (Ecast (Cbitcast ty) e) Q.

    (** [Cintegral] casts represent casts between integral types, e.g.
        - <<int>> -> <<short>>
        - <<short>> -> <<long>>
        - <<int>> -> <<unsigned int>>
        - <<enum Xxx>> -> <<int>>
        - <<int>> -> <<enum Xxx>>

        A conversion to an enumeration whose underlying type is not fixed also
        requires the value to be in the range of the enumeration
        ([enum_conv_ok]).
     *)
    Axiom wp_operand_cast_integral : forall e t Q,
        wp_operand e (fun v free =>
           [| enum_conv_ok tu (type_of e) t v |] **
           Exists v', [| conv_int tu (type_of e) t v v' |] ** Q v' free)
        |-- wp_operand (Ecast (Cintegral t) e) Q.

    Axiom wp_operand_cast_float2bool : forall e Q,
        wp_operand e (fun v free =>
           Exists v', [| conv_float tu (type_of e) Tbool v v' |] ** Q v' free)
        |-- wp_operand (Ecast Cfloat2bool e) Q.

    (** A conversion to an enumeration converts to its underlying type first
        (https://eel.is/c++draft/expr.static.cast#8). If the underlying type
        is not fixed, the result must also be in the range of the enumeration
        ([enum_conv_ok], with the result [v'] as a value of [t]).
     *)
    Axiom wp_operand_cast_float2int : forall e t Q,
        wp_operand e (fun v free =>
           Exists v', [| conv_float tu (type_of e) t v v' |] **
           [| enum_conv_ok tu t t v' |] ** Q v' free)
        |-- wp_operand (Ecast (Cfloat2int t) e) Q.

    Axiom wp_operand_cast_int2float : forall e t Q,
        wp_operand e (fun v free =>
           Exists v', [| conv_float tu (type_of e) t v v' |] ** Q v' free)
        |-- wp_operand (Ecast (Cint2float t) e) Q.

    (** The bits of the result are not specified if [v] is a NaN
        ([float_result]). *)
    Axiom wp_operand_cast_float : forall e t Q,
        wp_operand e (fun v free =>
           Exists v', [| conv_float tu (type_of e) t v v' |] **
           Forall v'', [| float_result v' v'' |] -* Q v'' free)
        |-- wp_operand (Ecast (Cfloat t) e) Q.

    Axiom wp_operand_cast_null : forall e ty Q,
        is_pointer ty ->
            wp_discard e (Q (Vptr nullptr)) (* note: [has_type v Tnullptr |-- has_type v (Tptr ty)] *)
        |-- wp_operand (Ecast (Cnull2ptr ty) e) Q.

    Axiom wp_operand_cast_null2memberptr : forall cls e ty Q,
            wp_discard e (Q (Vmember_ptr cls None))
        |-- wp_operand (Ecast (Cnull2memberptr $ Tmember_pointer (Tnamed cls) ty) e) Q.

    (* For backwards compatiblity, the C++ semantics allows treating 0-valued integer
       literals (of integral types) as synonymous with <<nullptr>>
       (cf. <https://en.cppreference.com/w/cpp/language/pointer#Null_pointers>).

       To make this rule compositional, we allow arbitrary integer expressions, but
       note that the front-end will only use this construct if the expression is
       exactly <<0>>.
     *)
    Axiom wp_operand_cast_null_int : forall e ty Q,
        can_represent_null (type_of e) ->
        is_pointer ty ->
            (letI* free := wp_discard e in
             Q (Vptr nullptr) free)
        |-- wp_operand (Ecast (Cnull2ptr ty) e) Q.

    (* note(gmm): in the clang AST, the subexpression is the call.
     * in essence, [Ecast Cuser] is a syntax annotation.
     *)
    Axiom wp_init_cast_user : forall e p ty Q,
        wp_init ty p e Q |-- wp_init ty p (Ecast Cuser e) Q.

    Axiom wp_operand_cast_user : forall e Q,
        wp_operand e Q |-- wp_operand (Ecast Cuser e) Q.

    (** [Cctor] casts are just syntactic sugar *)
    Axiom wp_operand_cast_ctor : forall t e Q,
        wp_operand e Q |-- wp_operand (Ecast (Cctor t) e) Q.

    (* TODO NAMES: does this need to check the types [t] and [t'] are
       consistent? *)
    Axiom wp_init_cast_ctor : forall p t' t e Q,
        wp_init t p e Q |-- wp_init t p (Ecast (Cctor t') e) Q.

    (*
    (** https://eel.is/c++draft/expr.reinterpret.cast

        NOTE there is a lot of subtlety around [reinterpret_cast]
     *)
    Axiom wp_operand_cast_reinterpret : forall e qt ty Q,
        match (* source *) type_of e , (* target *) qt with
        | Tptr _ , Tnum _ _ =>
          (* https://eel.is/c++draft/expr.reinterpret.cast#4
             A pointer can be explicitly converted to any integral type large
             enough to hold all values of its type. The mapping function is
             implementation-defined. *)
          wp_operand (Ecast (Cptr2int ty) e) Q
        | Tnum _ _ , Tptr _ =>
          (* A value of integral type or enumeration type can be explicitly
             converted to a pointer. A pointer converted to an integer of sufficient
             size (if any such exists on the implementation) and back to the same
             pointer type will have its original value; mappings between pointers
             and integers are otherwise implementation-defined. *)
          wp_operand (Ecast (Cint2ptr ty) e) Q
        | Tnullptr , Tnum _ _ =>
          (* A value of type [std​::​nullptr_t] can be converted to an integral type;
             the conversion has the same meaning and validity as a conversion of
             (void* )0 to the integral type.
           *)
          wp_operand e (fun _ free => Q (Vint 0) free)
        | Tptr (Tnum _ _), Tptr (Tnum W8 _) =>
          (* A narrow special case where the pointer does not change.
             This intentionally avoids the sources of struct pointers and union
             pointers because those might hit the "pointer-interconvertible"
             cases, where the pointer value might change.
           *)
            wp_operand e Q
        | ty1 , ty2 => UNSUPPORTED_reinterpret_cast ty1 ty2
        end
        |-- wp_operand (Ecast (Creinterpret qt) e) Q.
    *)

    (** Explicit casts are just sugar, the real cast is in the subexpression. *)
    Axiom wp_operand_explicit_cast : forall s t e Q,
          wp_operand e Q
      |-- wp_operand (Eexplicit_cast s t e) Q.

    Axiom wp_lval_explicit_cast : forall s t e Q,
          wp_lval e Q
      |-- wp_lval (Eexplicit_cast s t e) Q.

    Axiom wp_xval_explicit_cast : forall s t e Q,
          wp_xval e Q
      |-- wp_xval (Eexplicit_cast s t e) Q.

    (* TODO NAMES: does this need to check the types [t] and [t'] are
       consistent? *)
    Axiom wp_init_explicit_cast : forall p s t e Q,
          wp_init t p e Q
      |-- wp_init t p (Eexplicit_cast s t e) Q.

    (** You can cast anything to void, but an expression of type
        [void] can only be a pr_value *)
    Axiom wp_operand_cast_tovoid : forall e Q,
          wp_discard e (fun free => Q Vundef free)
      |-- wp_operand (Ecast C2void e) Q.

    Axiom wp_operand_cast_array2ptr : forall e Q,
        wp_glval e (fun p => Q (Vptr p))
        |-- wp_operand (Ecast Carray2ptr e) Q.

    (** [Cptr2int] exposes the pointer, which is expressed with [pinned_ptr]
     *)
    Axiom wp_operand_ptr2int : forall e ty Q,
        match drop_qualifiers (type_of e) , ty with
        | Tptr _ , Tnum sz sgn =>
          wp_operand e (fun v free => Exists p, [| v = Vptr p |] **
            (Forall va, pinned_ptr va p -* Q (Vint (match sgn with
                                                    | Signed => to_signed (int_rank.bitsize (genv_abi resolve) sz)
                                                    | Unsigned => trim (int_rank.bitsN (genv_abi resolve) sz)
                                                    end (Z.of_N va))) free))
        | _ , _ => False
        end
        |-- wp_operand (Ecast (Cptr2int ty) e) Q.
    (** [wp_operand_ptr2int_abi] is the axiom [wp_operand_ptr2int] with the ABI from [GenvAbi]. *)
    Lemma wp_operand_ptr2int_abi {info} {HA : GenvAbi resolve info} : forall e ty Q,
        match drop_qualifiers (type_of e) , ty with
        | Tptr _ , Tnum sz sgn =>
          wp_operand e (fun v free => Exists p, [| v = Vptr p |] **
            (Forall va, pinned_ptr va p -* Q (Vint (match sgn with
                                                    | Signed => to_signed (int_rank.bitsize info sz)
                                                    | Unsigned => trim (int_rank.bitsN info sz)
                                                    end (Z.of_N va))) free))
        | _ , _ => False
        end
        |-- wp_operand (Ecast (Cptr2int ty) e) Q.
    Proof. destruct HA as [<-]. exact: wp_operand_ptr2int. Qed.

    (** [Cint2ptr] uses "angelic non-determinism" to allow the developer to
        pick any pointer that was previously exposed as the given integer.
     *)
    Axiom wp_operand_int2ptr : forall e ty Q,
        match unptr ty with
        | Some ptype =>
          wp_operand e (fun v free => Exists va : N, [| v = Vint (Z.of_N va) |] **
             (([| (0 < va)%N |] **
               Exists p : ptr,
                 pinned_ptr va p **
                 has_type (Vptr p) (Tptr ptype) **
                 Q (Vptr p) free) \\//
              ([| va = 0%N |] ** Q (Vptr nullptr) free)))
        | _ => False
        end
        |-- wp_operand (Ecast (Cint2ptr ty) e) Q.

    (** * [Cderived2base]
        casts from a derived class to a base class. Casting is only permitted
        on pointers and references
        - references occur with lvalues and xvalues
        - pointers occur with prvalues

        NOTE these casts require a side-condition that the [path] is valid
             in the program. We express this using the [valid_ptr] side
             condition, i.e. [valid_ptr addr] requires that [addr] only
             has valid paths.
             It would technically be a little nicer if this side condition
             was checked at "compile" time rather than at runtime.
     *)
    Axiom wp_lval_cast_derived2base : forall e ty path Q,
      match drop_qualifiers (type_of e), drop_qualifiers ty with
      | Tnamed derived , Tnamed base =>
          match derived_to_base_ty derived (path ++ [Tnamed base]) with
          | Some off =>
            wp_glval e (fun addr free =>
              let addr' := addr ,, off in
              reference_to ty addr' ** Q addr' free)
          | _ => False
          end
      | _, _ => False
      end
      |-- wp_lval (Ecast (Cderived2base path (Tref ty)) e) Q.

    Axiom wp_xval_cast_derived2base : forall e ty path Q,
      match drop_qualifiers (type_of e), drop_qualifiers ty with
      | Tnamed derived , Tnamed base =>
          match derived_to_base_ty derived (path ++ [Tnamed base]) with
          | Some off =>
              wp_glval e (fun addr free =>
                let addr' := addr ,, off in
                reference_to ty addr' ** Q addr' free)
          | _ => False
          end
      | _, _ => False
      end
      |-- wp_xval (Ecast (Cderived2base path (Trv_ref ty)) e) Q.

    (** A null pointer converts to a null pointer ([conv.ptr]). *)
    Axiom wp_operand_cast_derived2base : forall e ty path Q,
      match drop_qualifiers <$> unptr (type_of e), drop_qualifiers ty with
      | Some (Tnamed derived) , Tnamed base =>
          match derived_to_base_ty derived (path ++ [Tnamed base]) with
          | Some off =>
            wp_operand e (fun v free =>
              match v with
              | Vptr addr =>
                  if bool_decide (addr = nullptr) then Q (Vptr nullptr) free
                  else
                    let addr' := addr ,, off in
                    has_type (Vptr addr') (Tptr ty) ** Q (Vptr addr') free
              | _ => False
              end)
          | _ => False
          end
      | _, _ => False
      end
      |-- wp_operand (Ecast (Cderived2base path (Tptr ty)) e) Q.

    (* [Cbase2derived] casts from a base class to a derived class.
     *)
    Axiom wp_lval_cast_base2derived : forall e ty path Q,
      match drop_qualifiers (type_of e), drop_qualifiers ty with
      | Tnamed base , Tnamed derived =>
          match base_to_derived_ty derived (path ++ [Tnamed base]) with
          | Some off =>
            wp_glval e (fun addr free =>
              let addr' := addr ,, off in
              reference_to ty addr' ** Q addr' free)
          | _ => False
          end
      | _, _ => False
      end
      |-- wp_lval (Ecast (Cbase2derived path (Tref ty)) e) Q.

    Axiom wp_xval_cast_base2derived : forall e ty path Q,
      match drop_qualifiers (type_of e), drop_qualifiers ty with
      | Tnamed base , Tnamed derived =>
          match base_to_derived_ty derived (path ++ [Tnamed base]) with
          | Some off =>
              wp_glval e (fun addr free =>
                let addr' := addr ,, off in
                reference_to ty addr' ** Q addr' free)
          | _ => False
          end
      | _, _ => False
      end
      |-- wp_xval (Ecast (Cbase2derived path (Trv_ref ty)) e) Q.

    (** A null pointer converts to a null pointer ([expr.static.cast]). *)
    Axiom wp_operand_cast_base2derived : forall e ty path Q,
         match drop_qualifiers <$> unptr (type_of e), drop_qualifiers ty with
         | Some (Tnamed base), Tnamed derived =>
             match base_to_derived_ty derived (path ++ [Tnamed base]) with
             | Some off =>
                wp_operand e (fun v free =>
                  match v with
                  | Vptr addr =>
                      if bool_decide (addr = nullptr) then Q (Vptr nullptr) free
                      else
                        let addr' := addr ,, off in
                        has_type (Vptr addr') (Tptr ty) ** Q (Vptr addr') free
                  | _ => False
                  end)
             | _ => False
             end
         | _, _ => False
        end
      |-- wp_operand (Ecast (Cbase2derived path (Tptr ty)) e) Q.

    (** * [Cdynamic]: <<dynamic_cast>> ([expr.dynamic.cast])

        Upcasts never reach these rules: cpp2v prints them as [Cderived2base].
        The operand's class [src] must carry [derivationR], which records the
        dynamic type; [with_mdc] reads it without consuming it. [dyncast]
        computes the result ([expr.dynamic.cast]/9). [dyncast_at] locates
        it: when the operand or the result is in a virtual base, the client
        gives the most-derived object and the virtual bases with
        [vbase_ptr].
        <https://eel.is/c++draft/expr.dynamic.cast> *)

    (** To a pointer to a class: a null operand gives null
        ([expr.dynamic.cast]/6), as does a failing cast (/9.3, /10). *)
    Axiom wp_operand_cast_dynamic_ptr : forall e ty Q,
      match drop_qualifiers <$> unptr (type_of e), drop_qualifiers ty with
      | Some (Tnamed src), Tnamed target =>
          wp_operand e (fun v free =>
            Exists p, [| v = Vptr p |] **
            if bool_decide (p = nullptr) then Q (Vptr nullptr) free
            else with_mdc p src (fun mdc =>
              match dyncast mdc target with
              | Some (Some r) => dyncast_at p r (fun r => Q (Vptr r) free)
              | Some None => Q (Vptr nullptr) free
              | None => UNSUPPORTED ("dynamic_cast: undetermined result", mdc, target)
              end))
      | _, _ => ERROR "dynamic_cast: not a cast between pointers to classes"
      end
      |-- wp_operand (Ecast (Cdynamic (Tptr ty)) e) Q.

    (** To <<cv void*>>: the most-derived object ([expr.dynamic.cast]/8). *)
    Axiom wp_operand_cast_dynamic_void : forall e ty Q,
      match drop_qualifiers <$> unptr (type_of e), drop_qualifiers ty with
      | Some (Tnamed src), Tvoid =>
          wp_operand e (fun v free =>
            Exists p, [| v = Vptr p |] **
            if bool_decide (p = nullptr) then Q (Vptr nullptr) free
            else with_mdc p src (fun mdc =>
              match mdc with
              | most_derived :: path =>
                  match path_shape_of resolve.(genv_tu) most_derived path with
                  | Some NvPath => Q (Vptr (p ,, base_to_derived most_derived path)) free
                  | Some (VbPath vb rest) =>
                      (* the offset to the [most_derived] object is not static:
                         the client gives the location of its virtual base [vb] *)
                      Exists pd, vbase_ptr most_derived vb pd (p ,, base_to_derived vb rest) **
                        (* as in [vimpl_call]: [pd] is the object with the path [[most_derived]] *)
                        ((Exists q, pd |-> derivationR most_derived [most_derived] q ** True) //\\
                         Q (Vptr pd) free)
                  | None => UNSUPPORTED ("dynamic_cast<void*>: unknown class on the path", mdc)
                  end
              | [] => UNREACHABLE "dynamic_cast: empty most-derived path"
              end))
      | _, _ => ERROR "dynamic_cast: not a cast from a pointer to a class to a pointer to void"
      end
      |-- wp_operand (Ecast (Cdynamic (Tptr ty)) e) Q.

    (** To a reference. A failing cast throws <<std::bad_cast>>
        ([expr.dynamic.cast]/10), and exceptions are not supported: that case
        is [UNSUPPORTED]. *)
    Axiom wp_lval_cast_dynamic_ref : forall e ty Q,
      match drop_qualifiers (type_of e), drop_qualifiers ty with
      | Tnamed src, Tnamed target =>
          wp_glval e (fun p free =>
            with_mdc p src (fun mdc =>
              match dyncast mdc target with
              | Some (Some r) => dyncast_at p r (fun r => Q r free)
              | Some None => UNSUPPORTED ("dynamic_cast: failing cast to a reference throws std::bad_cast", mdc, target)
              | None => UNSUPPORTED ("dynamic_cast: undetermined result", mdc, target)
              end))
      | _, _ => ERROR "dynamic_cast: not a cast between glvalues of class type"
      end
      |-- wp_lval (Ecast (Cdynamic (Tref ty)) e) Q.

    Axiom wp_xval_cast_dynamic_ref : forall e ty Q,
      match drop_qualifiers (type_of e), drop_qualifiers ty with
      | Tnamed src, Tnamed target =>
          wp_glval e (fun p free =>
            with_mdc p src (fun mdc =>
              match dyncast mdc target with
              | Some (Some r) => dyncast_at p r (fun r => Q r free)
              | Some None => UNSUPPORTED ("dynamic_cast: failing cast to a reference throws std::bad_cast", mdc, target)
              | None => UNSUPPORTED ("dynamic_cast: undetermined result", mdc, target)
              end))
      | _, _ => ERROR "dynamic_cast: not a cast between glvalues of class type"
      end
      |-- wp_xval (Ecast (Cdynamic (Trv_ref ty)) e) Q.

    (** * [Cderived2vbase]
        casts from a derived class to one of its _virtual_ base classes
        [vbase] (a conversion to a base of [vbase] is a [Cderived2base]
        of this cast).

        The location of a virtual base depends on the most-derived
        object, and the program reads it at run time through the
        object's vtable pointer (in the Itanium ABI). So the rules ask
        for a fraction of the object's identity token [derivationR
        derived path] (in any state: the token exists only while the
        vtable pointer is installed), and for [vbase_ptr derived vbase
        addr pvb], the location itself (persistent, and part of the
        object's [Rep]; see [vbaseR]). They return [pvb] and the same
        token.

        The conversion is defined while the object is built and not
        destroyed ([class.cdtor]/3). A virtual call through an implicit
        conversion of its object expression has a stronger condition
        ([class.cdtor]/4): see [wp_operand_member_call].

        A null pointer converts to a null pointer, without reading
        anything (https://eel.is/c++draft/conv.ptr). *)
    Axiom wp_lval_cast_derived2vbase : forall e ty Q,
      match drop_qualifiers (type_of e), drop_qualifiers ty with
      | Tnamed derived , Tnamed vbase =>
          wp_glval e (fun addr free =>
            Exists pvb path q, vbase_ptr derived vbase addr pvb **
            addr |-> derivationR derived path q **
            (addr |-> derivationR derived path q -* reference_to ty pvb ** Q pvb free))
      | _, _ => ERROR ("Cderived2vbase: not between classes", type_of e, ty)
      end
      |-- wp_lval (Ecast (Cderived2vbase (Tref ty)) e) Q.

    Axiom wp_xval_cast_derived2vbase : forall e ty Q,
      match drop_qualifiers (type_of e), drop_qualifiers ty with
      | Tnamed derived , Tnamed vbase =>
          wp_glval e (fun addr free =>
            Exists pvb path q, vbase_ptr derived vbase addr pvb **
            addr |-> derivationR derived path q **
            (addr |-> derivationR derived path q -* reference_to ty pvb ** Q pvb free))
      | _, _ => ERROR ("Cderived2vbase: not between classes", type_of e, ty)
      end
      |-- wp_xval (Ecast (Cderived2vbase (Trv_ref ty)) e) Q.

    Axiom wp_operand_cast_derived2vbase : forall e ty Q,
      match drop_qualifiers <$> unptr (type_of e), drop_qualifiers ty with
      | Some (Tnamed derived) , Tnamed vbase =>
          wp_operand e (fun v free =>
            match v with
            | Vptr addr =>
              if bool_decide (addr = nullptr) then Q (Vptr nullptr) free
              else
                Exists pvb path q, vbase_ptr derived vbase addr pvb **
                addr |-> derivationR derived path q **
                (addr |-> derivationR derived path q -*
                 has_type (Vptr pvb) (Tptr ty) ** Q (Vptr pvb) free)
            | _ => ERROR ("Cderived2vbase: not a pointer", v)
            end)
      | _, _ => ERROR ("Cderived2vbase: not between classes", type_of e, ty)
      end
      |-- wp_operand (Ecast (Cderived2vbase (Tptr ty)) e) Q.

    Axiom wp_lval_condition : Reduce (wp_cond wp_lval).
    Axiom wp_xval_condition : Reduce (wp_cond wp_xval).
    Axiom wp_operand_condition : Reduce (wp_cond wp_operand).

    Axiom wp_init_condition : forall ity ty addr tst th el Q,
        Unfold WPE.wp_test (wp_test tst (fun c free =>
           if c
           then wp_init ity addr th (fun frees => Q (frees >*> free))
           else wp_init ity addr el (fun frees => Q (frees >*> free))))
        |-- wp_init ity addr (Eif tst th el ty) Q.

    Axiom wp_lval_implicit : forall e Q,
        wp_lval e Q |-- wp_lval (Eimplicit e) Q.
    Axiom wp_xval_implicit : forall e Q,
        wp_xval e Q |-- wp_xval (Eimplicit e) Q.
    Axiom wp_operand_implicit : forall e Q,
        wp_operand e Q |-- wp_operand (Eimplicit e) Q.
    Axiom wp_init_implicit : forall ty e p Q,
        wp_init ty p e Q |-- wp_init ty p (Eimplicit e) Q.

    (** `sizeof(ty)`
        https://eel.is/c++draft/expr.sizeof#1 and https://eel.is/c++draft/expr.sizeof#2
        When applied to a reference type, the size of the referenced type is used.

        While <<size_t>> is large enough to constrain the size in bytes of any object,
        <https://eel.is/c++draft/support.types#layout-3>

        > The type <<size_t>> is an implementation-defined unsigned integer type that
        > is large enough to contain the size in bytes of any object ([expr.sizeof]).

        dynamic expressions such as <<sizeof(int[n])>> for a variable <<n>> would allow
        constructing a value that violates this. Therefore, we require
        [has_type_prop sz (abi.size_t_type (genv_abi resolve))].
     *)
    Axiom wp_operand_sizeof : forall ety ty Q,
        Exists sz,
          [| size_of (drop_reference $ get_type ety) = Some sz |] **
          [| has_type_prop sz (abi.size_t_type (genv_abi resolve)) |] **
          Q (Vn sz) FreeTemps.id
        |-- wp_operand (Esizeof ety ty) Q.
    (** [wp_operand_sizeof_abi] is the axiom [wp_operand_sizeof] with the ABI from [GenvAbi]. *)
    Lemma wp_operand_sizeof_abi {info} {HA : GenvAbi resolve info} : forall ety ty Q,
        Exists sz,
          [| size_of (drop_reference $ get_type ety) = Some sz |] **
          [| has_type_prop sz (abi.size_t_type info) |] **
          Q (Vn sz) FreeTemps.id
        |-- wp_operand (Esizeof ety ty) Q.
    Proof. destruct HA as [<-]. exact: wp_operand_sizeof. Qed.

    (** `alignof(e)`
        https://eel.is/c++draft/expr.alignof

        NOTE: We do not require [has_type] in [wp_operand_alignof], this is guaranteed
        by the compiler.
     *)
    Axiom wp_operand_alignof : forall ety ty Q,
        Exists align,
          [| align_of (drop_reference $ get_type ety) = Some align |] **
          [| has_type_prop align (abi.size_t_type (genv_abi resolve)) |] **
          Q (Vn align) FreeTemps.id
        |-- wp_operand (Ealignof ety ty) Q.
    (** [wp_operand_alignof_abi] is the axiom [wp_operand_alignof] with the ABI from [GenvAbi]. *)
    Lemma wp_operand_alignof_abi {info} {HA : GenvAbi resolve info} : forall ety ty Q,
        Exists align,
          [| align_of (drop_reference $ get_type ety) = Some align |] **
          [| has_type_prop align (abi.size_t_type info) |] **
          Q (Vn align) FreeTemps.id
        |-- wp_operand (Ealignof ety ty) Q.
    Proof. destruct HA as [<-]. exact: wp_operand_alignof. Qed.

    (** <<offsetof(cls, f)>>
        https://eel.is/c++draft/support.types.layout#1

        cpp2v prints [Eoffsetof] only if [f] is a field that [cls] itself
        declares. The other designators are [Eunsupported]: a nested field
        (<<offsetof(cls, f.g)>>), an array element, a field of a base class, and
        a field of an anonymous member. Clang and GCC reject a bit-field.

        For a class that is not a standard-layout class, <<offsetof>> is
        conditionally-supported. Clang and GCC support it and give the offset in
        the layout of the class. [offset_of] gives the same offset, because
        cpp2v prints the layout that Clang uses.
     *)
    Axiom wp_operand_offsetof : forall cls f ty Q,
        Exists off,
          [| offset_of resolve cls (Nid f) = Some off |] **
          [| has_type_prop (Vint off) (drop_qualifiers ty) |] **
          Q (Vint off) FreeTemps.id
        |-- wp_operand (Eoffsetof (Tnamed cls) f ty) Q.

    (** * Function calls

        The next few axioms rely on the evaluation order specified
        since C++17 (implemented in Clang >= 4):
        to evaluate [f(args)], [f] is evaluated before [args].

        Summary of the change: <https://stackoverflow.com/a/38798487/53974>.
        Official references (from <http://clang.llvm.org/cxx_status.html>):
        <http://www.open-std.org/jtc1/sc22/wg21/docs/papers/2016/p0400r0.html>
        <http://www.open-std.org/jtc1/sc22/wg21/docs/papers/2016/p0145r3.pdf>
     *)

    Axiom wp_lval_call : forall f (es : list Expr) Q (ty := type_of (Ecall f es)),
        wp_call (evaluation_order.order_of (language_version tu) OOCall) (type_of f) f es (fun res free =>
           Reduce (lval_receive ty res $ fun v => Q v free))
        |-- wp_lval (Ecall f es) Q.

    Axiom wp_xval_call : forall f (es : list Expr) Q (ty := type_of (Ecall f es)),
        wp_call (evaluation_order.order_of (language_version tu) OOCall) (type_of f) f es (fun res free =>
           Reduce (xval_receive ty res $ fun v => Q v free))
        |-- wp_xval (Ecall f es) Q.

    Axiom wp_operand_call : forall f es Q (ty := type_of (Ecall f es)),
        wp_call (evaluation_order.order_of (language_version tu) OOCall) (type_of f) f es (fun res free =>
           operand_receive ty res $ fun v => Q v free)
       |-- wp_operand (Ecall f es) Q.

    Axiom wp_init_call : forall f es Q (addr : ptr) ty,
        (letI* res, free := wp_call (evaluation_order.order_of (language_version tu) OOCall) (type_of f) f es in
             Reduce (init_receive addr res $ Q free))
      |-- wp_init ty addr (Ecall f es) Q.

    (** * Member calls *)

    Axiom wp_lval_member_call : forall arrow ct fty f obj es vc cv nm Q,
        arrow_aggregate_type arrow (decltype_of_expr obj) = Some (vc, cv, nm) ->
        explicit_dtor_ok ct f = true ->
        receiver_shape_of ct obj = RPlain ->
        (let ty := type_of $ Emember_call arrow (inl (f, ct, fty)) obj es in
         let* res, free :=
           wp_mcall arrow (dispatch ct fty f $ tqualified cv (Tnamed nm)) (evaluation_order.order_of (language_version tu) OOCall) obj fty es in
         lval_receive ty res $ fun v => Q v free)
        |-- wp_lval (Emember_call arrow (inl (f, ct, fty)) obj es) Q.

    Axiom wp_xval_member_call : forall arrow ct fty f obj es vc cv nm Q,
       arrow_aggregate_type arrow (decltype_of_expr obj) = Some (vc, cv, nm) ->
       explicit_dtor_ok ct f = true ->
       receiver_shape_of ct obj = RPlain ->
       (let ty := type_of $ Emember_call arrow (inl (f, ct, fty)) obj es in
        let* res, free :=
          wp_mcall arrow (dispatch ct fty f $ tqualified cv (Tnamed nm)) (evaluation_order.order_of (language_version tu) OOCall) obj fty es in
        xval_receive ty res $ fun v => Q v free)
      |-- wp_xval (Emember_call arrow (inl (f, ct, fty)) obj es) Q.

    Axiom wp_operand_member_call : forall arrow ct fty f obj es vc cv nm Q,
        arrow_aggregate_type arrow (decltype_of_expr obj) = Some (vc, cv, nm) ->
        explicit_dtor_ok ct f = true ->
        receiver_shape_of ct obj = RPlain ->
        (let ty := type_of $ Emember_call arrow (inl (f, ct, fty)) obj es in
         let* res, free :=
           wp_mcall arrow (dispatch ct fty f $ tqualified cv (Tnamed nm)) (evaluation_order.order_of (language_version tu) OOCall) obj fty es in
         operand_receive ty res $ fun v => Q v free)
      |-- wp_operand (Emember_call arrow (inl (f, ct, fty)) obj es) Q.

    Axiom wp_init_member_call : forall arrow ct f fty es (addr : ptr) vc cv nm obj ty Q,
        arrow_aggregate_type arrow (decltype_of_expr obj) = Some (vc, cv, nm) ->
        explicit_dtor_ok ct f = true ->
        receiver_shape_of ct obj = RPlain ->
        (let* res, free :=
           wp_mcall arrow (dispatch ct fty f $ tqualified cv (Tnamed nm)) (evaluation_order.order_of (language_version tu) OOCall) obj fty es in
         init_receive addr res $ Q free)
     |-- wp_init ty addr (Emember_call arrow (inl (f, ct, fty)) obj es) Q.

    (** An explicit destructor call on a class with virtual bases. *)
    Axiom wp_operand_member_call_dtor_complete : forall arrow ct fty cls obj es vc cv nm Q,
        arrow_aggregate_type arrow (decltype_of_expr obj) = Some (vc, cv, nm) ->
        receiver_shape_of ct obj = RPlain ->
        (let ty := type_of $ Emember_call arrow (inl (Nscoped cls Ndtor, ct, fty)) obj es in
         let* res, free :=
           wp_mcall arrow (dtor_complete_invoke ct nm) (evaluation_order.order_of (language_version tu) OOCall) obj fty es in
         operand_receive ty res $ fun v => Q v free)
      |-- wp_operand (Emember_call arrow (inl (Nscoped cls Ndtor, ct, fty)) obj es) Q.

    (** Virtual calls whose object expression is an implicit conversion to a
        virtual base ([RVbase]; see [vbase_invoke]). *)
    Axiom wp_lval_member_call_vbase : forall arrow fty f obj e0 vty nv es vc cv nm Q,
        arrow_aggregate_type arrow (decltype_of_expr obj) = Some (vc, cv, nm) ->
        explicit_dtor_ok Virtual f = true ->
        receiver_shape_of Virtual obj = RVbase e0 vty nv ->
        (let ty := type_of $ Emember_call arrow (inl (f, Virtual, fty)) obj es in
         let* res, free :=
           wp_mcall arrow (vbase_invoke arrow e0 vty nv nm (dispatch Virtual fty f $ tqualified cv (Tnamed nm))) (evaluation_order.order_of (language_version tu) OOCall) e0 fty es in
         lval_receive ty res $ fun v => Q v free)
        |-- wp_lval (Emember_call arrow (inl (f, Virtual, fty)) obj es) Q.

    Axiom wp_xval_member_call_vbase : forall arrow fty f obj e0 vty nv es vc cv nm Q,
        arrow_aggregate_type arrow (decltype_of_expr obj) = Some (vc, cv, nm) ->
        explicit_dtor_ok Virtual f = true ->
        receiver_shape_of Virtual obj = RVbase e0 vty nv ->
        (let ty := type_of $ Emember_call arrow (inl (f, Virtual, fty)) obj es in
         let* res, free :=
           wp_mcall arrow (vbase_invoke arrow e0 vty nv nm (dispatch Virtual fty f $ tqualified cv (Tnamed nm))) (evaluation_order.order_of (language_version tu) OOCall) e0 fty es in
         xval_receive ty res $ fun v => Q v free)
        |-- wp_xval (Emember_call arrow (inl (f, Virtual, fty)) obj es) Q.

    Axiom wp_operand_member_call_vbase : forall arrow fty f obj e0 vty nv es vc cv nm Q,
        arrow_aggregate_type arrow (decltype_of_expr obj) = Some (vc, cv, nm) ->
        explicit_dtor_ok Virtual f = true ->
        receiver_shape_of Virtual obj = RVbase e0 vty nv ->
        (let ty := type_of $ Emember_call arrow (inl (f, Virtual, fty)) obj es in
         let* res, free :=
           wp_mcall arrow (vbase_invoke arrow e0 vty nv nm (dispatch Virtual fty f $ tqualified cv (Tnamed nm))) (evaluation_order.order_of (language_version tu) OOCall) e0 fty es in
         operand_receive ty res $ fun v => Q v free)
        |-- wp_operand (Emember_call arrow (inl (f, Virtual, fty)) obj es) Q.

    Axiom wp_init_member_call_vbase : forall arrow f fty es (addr : ptr) vc cv nm obj e0 vty nv ty Q,
        arrow_aggregate_type arrow (decltype_of_expr obj) = Some (vc, cv, nm) ->
        explicit_dtor_ok Virtual f = true ->
        receiver_shape_of Virtual obj = RVbase e0 vty nv ->
        (let* res, free :=
           wp_mcall arrow (vbase_invoke arrow e0 vty nv nm (dispatch Virtual fty f $ tqualified cv (Tnamed nm))) (evaluation_order.order_of (language_version tu) OOCall) e0 fty es in
         init_receive addr res $ Q free)
     |-- wp_init ty addr (Emember_call arrow (inl (f, Virtual, fty)) obj es) Q.

    Axiom wp_operand_operator_call : forall oo oi es (ty := type_of $ Eoperator_call oo oi es) Q,
        (letI* res, free := wp_operator_call oo oi es in
         operand_receive ty res $ fun v => Q v free)
     |-- wp_operand (Eoperator_call oo oi es) Q.
    Axiom wp_lval_operator_call : forall oo oi es (ty := type_of $ Eoperator_call oo oi es) Q,
        (letI* res, free := wp_operator_call oo oi es in
         lval_receive ty res $ fun v => Q v free)
     |-- wp_lval (Eoperator_call oo oi es) Q.
    Axiom wp_xval_operator_call : forall oo oi es (ty := type_of $ Eoperator_call oo oi es) Q,
        (letI* res, free := wp_operator_call oo oi es in
         xval_receive ty res $ fun v => Q v free)
     |-- wp_xval (Eoperator_call oo oi es) Q.
    Axiom wp_init_operator_call : forall addr oo oi es (ty := type_of $ Eoperator_call oo oi es) Q,
        (letI* res, free := wp_operator_call oo oi es in
         init_receive addr res $ Q free)
     |-- wp_init ty addr (Eoperator_call oo oi es) Q.

    (* null *)
    Axiom wp_null : forall Q,
      Q (Vptr nullptr) FreeTemps.id
      |-- wp_operand Enull Q.

    (** The lifetime of an object can be ended at an arbitrary point
        without calling the destructor
        (<http://eel.is/c++draft/basic.life#5>). According to
        <http://eel.is/c++draft/basic.life#5>, a program has UB if it
        depends on the side effects of the destructor if it is not
        explicitly called before the storage is reused. This is
        reflected here by not doing the ownership manipulation that
        the destructor would potentially do. *)
    Axiom end_provides_storage : forall storage_ptr obj_ptr aty sz,
       size_of aty = Some sz ->
       provides_storage storage_ptr obj_ptr aty ** obj_ptr |-> anyR aty 1$m
       |-- |={⊤}=> (storage_ptr |-> blockR sz 1$m).

    (** temporary expressions
       note(gmm): these axioms should be reviewed thoroughly
     *)
    (* Clang's documentation for [ExprWithCleanups] states:

       > Represents an expression – generally a full-expression – that
       > introduces cleanups to be run at the end of the sub-expression's
       > evaluation.

       Therefore, we destroy temporaries created when evaluating [e]
       before running the continuation.

       These nodes are not no-ops. Many rules destroy temporaries at the
       end of a full-expression
       (<https://eel.is/c++draft/class.temporary#4>) on their own, e.g.
       [wp_expr], [wp_decl_var], [wp_return], [wpi] and the rules for
       conditions; there, [Eandclean] is redundant. Other rules rely on it:

       - [wp_decl] passes the temporaries of a [Dinit] initializer (a
         static or thread-local variable) to its continuation, which
         keeps them until the end of the enclosing block.
       - [wp_decl] destroys the temporaries of a [Ddecompose] initializer
         only after the bindings are initialized.
       - Clang keeps an [ExprWithCleanups] on each default member
         initializer, and cpp2v prints it at each use. In an aggregate
         initialization, [Eandclean] is therefore under [Edefault_init]
         in the [Einitlist], without being a full-expression, and the
         temporaries of one member are destroyed before the next member
         is initialized.

         This matches the code Clang generates and differs from the
         standard, where these temporaries live until the end of the
         enclosing full-expression
         (<https://eel.is/c++draft/intro.execution#3.5>, CWG1343). GCC
         follows the standard. See
         <https://github.com/llvm/llvm-project/issues/65282> and
         <https://github.com/SkyLabsAI/BRiCk/issues/501>.

       Default arguments do not have this problem: Clang drops the
       [ExprWithCleanups] of a default argument at its use, so its
       temporaries are destroyed by the caller's full-expression.

       These rules destroy every temporary of [e], which is wrong for
       temporaries whose lifetime is extended
       (<https://eel.is/c++draft/class.temporary#6>). They are sound only
       because no rule evaluates [Eextended_temp], the node for those;
       supporting lifetime extension requires revisiting them.
     *)
    Axiom wp_lval_clean : forall e Q,
          wp_lval e (fun p frees => interp frees $ Q p FreeTemps.id)
      |-- wp_lval (Eandclean e) Q.
    Axiom wp_xval_clean : forall e Q,
          wp_xval e (fun p frees => interp frees $ Q p FreeTemps.id)
      |-- wp_xval (Eandclean e) Q.
    Axiom wp_operand_clean : forall e Q,
          wp_operand e (fun v frees => interp frees $ Q v FreeTemps.id)
      |-- wp_operand (Eandclean e) Q.
    Axiom wp_init_clean : forall ty e addr Q,
          wp_init ty addr e (fun frees => interp frees $ Q FreeTemps.id)
      |-- wp_init ty addr (Eandclean e) Q.

    (** [Ematerialize_temp e ty] is an xvalue that gets memory (with automatic
        storage duration) and initializes it using the expression.
     *)
    Axiom wp_xval_temp : forall e Q,
        (let ty := type_of e in
         Forall a : ptr,
         wp_initialize ty a e (fun frees => Q a (FreeTemps.delete None ty a >*> frees)))
        |-- wp_xval (Ematerialize_temp e Xvalue) Q.

    Axiom wp_lval_temp : forall e Q,
        (let ty := type_of e in
         Forall a : ptr,
         wp_initialize ty a e (fun frees => Q a (FreeTemps.delete None ty a >*> frees)))
        |-- wp_lval (Ematerialize_temp e Lvalue) Q.

    (** Pseudo destructors arise from calling the destructor on
        an object of templated type when the type is instantiated
        with a primitive. For example,

        <<
          template<typename T> void destroy_it(T* t) { t->~T(); }
        >>

        with [T = int].

        To maintain similarity with the rest of the system,
        the C++ abstract machine "implements" this with what is (essentially)
        a function with the specification:

        [[
           \pre this |-> anyR ty 1
           \post this |-> tblockR ty
        ]]

        Note that the memory is *not* returned to the C++ abstract
        machine because this is not reclaimation for an object going
        out of scope.

        TODO(gmm): These two rules are conservative.
        - They requires a mutable object which means that it can not be used
          to destroy <const> objects.
     *)
    Axiom wp_operand_pseudo_destructor : forall e ty Q,
        (letI* v, free := wp_glval e in
         v |-> anyR ty 1$m ** (v |-> tblockR ty 1$m -* Q Vvoid free))
        |-- wp_operand (Epseudo_destructor false ty e) Q.
    Axiom wp_operand_pseudo_destructor_arrow : forall e ty ety (_ : (unptr $ type_of e) = Some ety) Q,
        (letI* v, free := wp_glval (Ederef e ety) in
         v |-> anyR ty 1$m ** (v |-> tblockR ty 1$m -* Q Vvoid free))
        |-- wp_operand (Epseudo_destructor true ty e) Q.

    (* [Eimplicit_init] nodes reflect implicit /value initializations/ which are inserted
       into the AST by Clang [1]. The C++ standard states that value initializations [2]
       are equivalent to zero initializations for non-class and non-array types [3];
       zero initializations are documented here [4].

       [1] https://clang.llvm.org/doxygen/classclang_1_1ImplicitValueInitExpr.html#details
       [2] https://eel.is/c++draft/dcl.init#general-8
       [3] https://eel.is/c++draft/dcl.init#general-8.3
       [4] https://eel.is/c++draft/dcl.init#general-6
     *)

    #[local] Notation zero_init_val := (zero_init_val tu).

    Axiom wp_operand_implicit_init : forall ty v Q,
          zero_init_val ty = Some v ->
          Q v FreeTemps.id
      |-- wp_operand (Eimplicit_init ty) Q.

    (** [wp_init] constructs complete objects, and base-class subobjects
        of classes without virtual bases.

        For a class with virtual bases, a complete object needs more than
        a call to the constructor, which only constructs the non-virtual
        part: the virtual bases are constructed first (see
        [wp_init_complete_vstruct]). We consult the global environment
        [resolve] rather than [tu] for this, because a translation unit that
        only declares [cls] must not fall back to the plain call.

        The class must have a size: a body, or an opaque record.
        Otherwise [tblockR] below would describe no storage (the class has
        no size), which would make the rule vacuous instead of stuck: the
        constructor would never be called and [Q] would never be proved. *)
    Axiom wp_init_constructor : forall cls ty cv (this : ptr) cnd es Q,
      decompose_type ty = (cv, Tnamed cls) ->
        match glob_def resolve cls with
        | Some (Gvstruct vs) =>
          wp_init_complete_vstruct tu ρ cls vs cv this cnd es Q
        | Some (Gstruct _ | Gunion _ | Gopaque _) =>
        (* NOTE because the AST does not include the types of the arguments of
           the constructor, we have to look up the type in the environment.
         *)
           match type_of_ctor tu cnd with
           | Some ctor_type =>
             match marg_types ctor_type with
             | Some arg_types =>
                letI* _, argps, ifree, free := wp_args evaluation_order.nd nil arg_types es in
                |> (this |-> tblockR (Tnamed cls) 1$m -*
                   (* ^^ The semantics currently has constructors take ownership of a [tblockR] *)
                   letI* resultp := wp_fptr ctor_type (_global cnd) (this :: argps) in
                   letI* := interp ifree in
                    (* in the semantics, constructors return [void] *)
                    resultp |-> primR Tvoid 1$m Vvoid **
                    let Q := Q free in
                    if q_const cv
                    then wp_make_const tu this (Tnamed cls) Q
                    else Q)
             | _ => False (* unreachable b/c we got a constructor *)
             end
           | _ => ERROR ("Constructor not found.", cnd)
           end
        | _ => ERROR ("Constructor of a class without a body.", cls)
        end
      |-- wp_init ty this (Econstructor cnd es ty) Q.

    Axiom wp_init_inherited_constructor : forall cls ty cv (this : ptr) cnd vars Q,
      decompose_type ty = (cv, Tnamed cls) ->
        match glob_def resolve cls with
        | Some (Gvstruct _) =>
          UNSUPPORTED ("inherited constructor of a class with virtual bases", cnd)
        | Some (Gstruct _ | Gunion _ | Gopaque _) =>
        (* NOTE because the AST does not include the types of the arguments of
           the constructor, we have to look up the type in the environment.
         *)
           match type_of_ctor tu cnd with
           | Some ctor_type =>
             match marg_types ctor_type with
             | Some arg_types =>
                |> (this |-> tblockR (Tnamed cls) 1$m -*
                   (* ^^ The semantics currently has constructors take ownership of a [tblockR] *)
                   letI* resultp := wp_fptr ctor_type (_global cnd) (this :: List.map (_local ρ) vars) in
                    (* in the semantics, constructors return [void] *)
                    resultp |-> primR Tvoid 1$m Vvoid **
                    let Q := Q FreeTemps.id in
                    if q_const cv
                    then wp_make_const tu this (Tnamed cls) Q
                    else Q)
             | _ => False (* unreachable b/c we got a constructor *)
             end
           | _ => ERROR ("Constructor not found.", cnd)
           end
        | _ => ERROR ("Constructor of a class without a body.", cls)
        end
      |-- wp_init ty this (Einherited_constructor cnd vars ty) Q.

    Axiom wp_init_lambda : forall ty cls (this : ptr) es Q,
          wp_init ty this (Einitlist es None (Tnamed cls)) Q
      |-- wp_init ty this (Elambda cls es) Q.

    (** Initializing an array using an initializer list.
        In the clang AST, the types [ty] and [Tarray ety sz] are now always the
        same, in particular, in the expression `new C[10]{}`. We say that
        the index to [wp_init] is the dynamic type and [type_of (Einitlist ..)]
        is the static type. For santity, we require that the general shape of the
        two types match, but we pull the size of the array from the dynamic type.
     *)
    Axiom wp_init_initlist_array : forall ls fill ty ety (sz : N) (base : ptr) Q, (* sz' <= sz *)
          is_array_of ty ety ->
          wp_array_init_fill ety base ls fill sz Q
      |-- wp_init (Tarray ety sz) base (Einitlist ls fill ty) Q.

    (** Value-initializing an array of primitives. Like the scalar cases of
        [wp_initialize] and [wp_array_init_fill], the elements live at the
        unqualified element type, with const ownership for const elements. *)
    Axiom wp_init_implicit_init_array : forall sz ety (base : ptr) aty default Q,
        is_array_of aty ety ->
        get_default ety = Some default ->
        let cv := take_qualifiers ety in
        let ety' := erase_qualifiers ety in
        (base |-> type_ptrR (Tarray ety' sz) -*
         base |-> arrayR ety' (primR ety' (cQp.mk (q_const cv) 1)) (replicateN sz default) -*
         Q FreeTemps.id)
      |-- wp_init (Tarray ety sz) base (Eimplicit_init aty) Q.

    (* https://eel.is/c++draft/dcl.init#general-7.2 says that "To
    default-initialize an object of type T means: If T is an array type, each
    element is default-initialized." Clang emits [Econstructor ... (Tarray
    (Tnamed ...))] initializing expressions for those cases, where the
    Econstructor node indicates the constructor for the *elements* in the
    array.

    We assume that the elements of the array are initialized from
    left to right, i.e. from the first element to the last element. The
    standard is not explicit about the initialization order for default
    initialization of arrays, but the standard does explicitly specify this
    ordering for arrays with an explicit element list
    <https://eel.is/c++draft/dcl.init#general-15.5>. The standard also demands
    destructors to be run in opposite order <https://eel.is/c++draft/dcl.init.general#19>,
    and it's expected that every object "is destroyed in the exact reverse order
    it was constructed." (<https://doi.org/10.1145/2103656.2103718>,
    <https://eel.is/c++draft/expr.delete#6>). Therefore, it seems
    reasonable to assume that the same ordering applies for default
    initialization. For this reason, the rule for default initalization
    simply defers to the rule for initialization with an empty initializer
    list. *)
    Axiom wp_init_default_array : forall ty ety sz base ctorname args Q,
          is_array_of ty ety ->
          wp_array_init_fill ety base [] (Some $ Econstructor ctorname args ety) sz Q
      |-- wp_init (Tarray ety sz) base (Econstructor ctorname args ty) Q.

    Axiom wp_operand_initlist_default : forall t Q,
          match get_default t with
          | None => False
          | Some v => Q v FreeTemps.id
          end
      |-- wp_operand (Einitlist nil None t) Q.

    Axiom wp_operand_initlist_prim : forall t e Q,
          (if prim_initializable t
           then wp_operand e Q
           else False)
      |-- wp_operand (Einitlist (e :: nil) None t) Q.

    (** Using an initializer list to create a `struct`.

       NOTE clang elaborates the initializer list to directly match the members
       of the target class. For example, consider `struct C { int x; int y{3}; };`
       1. `{0}` is elaborated into `{0, 3}`;
       2. `{.y = 7, .x = 2}` is elaborated into `{2, 7}`

       Base classes are also elements. See https://eel.is/c++draft/dcl.init.aggr#2.2

       Note: the C++ standard text provides a special caveat for members
       of anonymous unions, but cpp2v represents anonymous unions as regular
       named unions and the front-end desugars initializer lists accordingly.
     *)
    Axiom wp_init_initlist_struct : forall cls (base : ptr) cv es ty Q,
        decompose_type ty = (cv, Tnamed cls) ->
        (let do_const Q :=
           if q_const cv
           then wp_make_const tu base (Tnamed cls) Q
           else Q
         in
         match tu.(types) !! cls with
         | Some (Gstruct s) =>
             letI* free := wp_struct_initlist cls s es base in
             do_const (Q free)
         | _ => False
         end)
      |-- wp_init ty base (Einitlist es None ty) Q.

    Axiom wp_init_initlist_union : forall cls (base : ptr) fld cv e ty Q,
        decompose_type ty = (cv, Tnamed cls) ->
        (let do_const Q :=
           if q_const cv
           then wp_make_const tu base (Tnamed cls) Q
           else Q
         in
         match tu.(types) !! cls with
         | Some (Gunion u) =>
             letI* free := wp_union_initlist cls u fld e base in
             do_const (Q free)
         | _ => False
         end)
      |-- wp_init ty base (Einitlist_union fld e ty) Q.

    (** ** <<std::initializer_list>>

        [Einitlist_std backing ty] is the implicit construction of a
        <<std::initializer_list<E> >> from the backing array [backing], of type
        <<const E[N]>> (<https://eel.is/c++draft/dcl.init.list#5>).

        The class has no specified data members, so rather than describe the
        result directly this rule reduces to the constructor call that builds it
        -- following [wp_init_binop_spaceship] above -- and leaves the
        representation to whoever specifies that constructor. [backing] is a
        subexpression of that call, so its evaluation and [FreeTemps] are the
        call machinery's job.

        See [std_initlist_ctor] in ../syntax/types.v, which names the
        constructor and records why that signature. The third side condition
        requires [tu] to actually declare it, so the rule is inapplicable -- not
        wrong -- on a standard library that provides a different form. The
        [decltype.of_expr] premise typechecks the node we produce; it is weak
        today, but it is the hook for a stricter check.

        This rule applies only when the elements are not of scalar type. For
        scalar elements, the backing array is a potentially non-unique object
        and [wp_init_initlist_std_scalar] below applies instead. This rule
        materializes [backing] as an ordinary temporary, with full ownership,
        and that is correct only for an object that no other object can share
        an address with.

        NOTE this covers only backing arrays whose lifetime ends with the
        enclosing full-expression. The lifetime-extended case, e.g.
        <<std::initializer_list<int> il = {1,2,3};>>, additionally requires
        rules for [Eextended_temp], which BRiCk does not yet have. *)
    Axiom wp_init_initlist_std : forall cls (base : ptr) cv ty backing aety (n : N) Q,
        decompose_type ty = (cv, Tnamed cls) ->
        drop_qualifiers (drop_reference (type_of backing)) = Tarray aety n ->
        is_scalar_type aety = false ->
        std_initlist_ctor_available tu cls aety = true ->
        (let e := Econstructor (std_initlist_ctor tu.(abi) cls aety)
                    [Ecast Carray2ptr backing; Eint (Z.of_N n) (abi.size_t_type tu.(abi))] ty in
         [| decltype.of_expr e = Some ty |] ∗
         wp_init ty base e Q)
      |-- wp_init ty base (Einitlist_std backing ty) Q.

  End with_resolve.

  (* `Earrayloop_init` needs to extend the region, so we need to start a new section. *)
  Section with_resolve__arrayloop.
    Context `{Σ : cpp_logic} {σ : genv}.
    Variable (tu : translation_unit).

    #[local] Notation interp := (interp tu).
    #[local] Notation _arrayloop_init := (_arrayloop_init tu).

    (* `Earrayloop_init` and `Earrayloop_index` correspond, respectively,
       to the `ArrayInitLoopExpr`[1] and `ArrayInitIndexExpr`[2] expressions
       from clang. While these expressions are not a part of the C++ standard,
       we can still ascribe a useful semantics.

       In particular, this is a restricted loop so we ascribe the semantics by
       unrolling. On each iteration, the C++ Abstract Machine binds a distinguished
       variable ("!loop_index", which is not a valid identifier in C++) so that
       `Earrayloop_index` can read the value. We semantically treat this variable
       as a constant, so we only give `1/2` fraction to it and demand it back at the
       end of each iteration, preferring to do the incrementing in the logic rather
       than using the program syntax.

       For example, the following `Earrayloop_init` expression has the same
       semantics as the C++ loop which follows it /except/ that the array
       we are initializing is only evaluated once (c.f. [1]):
       ```
       (* Coq *)
       Earrayloop_init 16 target init (Tarray ``::uint8`` 16)

       (* C++ *)
       for (int "!loop_index" = 0; "!loop_index" < 16; "!loop_index"++) {
           target["!loop_index"] = init;
       }
       ```

       [1] https://clang.llvm.org/doxygen/classclang_1_1ArrayInitLoopExpr.html#details
       [2] https://clang.llvm.org/doxygen/classclang_1_1ArrayInitIndexExpr.html#details
     *)

    (* Maybe we can `Rbind (opaque n) p`, and then add `_opaque` to encapsulate looking this up in the region;
       the new premise would be (after Loc:=ptr goes in) `Q _opaque` *)

    Axiom wp_lval_opaque_ref : forall n ρ ty Q,
          wp_lval tu ρ (Evar (localname.opaque n) ty) Q
      |-- wp_lval tu ρ (Eopaque_ref n (Tref ty)) Q.

    Axiom wp_xval_opaque_ref : forall n ρ ty Q,
          wp_lval tu ρ (Evar (localname.opaque n) ty) Q
      |-- wp_xval tu ρ (Eopaque_ref n (Trv_ref ty)) Q.

    (** A prvalue [Eopaque_ref] is the value of the common operand of [Eif2],
        which [wp_cond2_common] puts in a temporary. Its value is the result of
        the lvalue-to-rvalue conversion of this temporary. Thus
        [wp_operand_cast_l2r] gives the premise about memory: the temporary holds
        an initialized value of type [ty], and the proof keeps its ownership. This
        is important, because the test and the result both read the temporary.

        [is_value_type ty] excludes class types and reference types. For a
        reference type, [Evar] would read a reference variable. *)
    Axiom wp_operand_opaque_ref : forall n ρ ty Q,
          is_value_type ty ->
          wp_operand tu ρ (Ecast Cl2r (Evar (localname.opaque n) ty)) Q
      |-- wp_operand tu ρ (Eopaque_ref n ty) Q.

    (* Maybe do something similar to what was suggested for `wp_lval_opaque_ref` above. *)
    Axiom wp_operand_arrayloop_index : forall ρ level ty Q,
          Exists v,
            ((Exists q, _local ρ (localname.arrayloop_index level)
                               |-> primR (erase_qualifiers ty) q v) **
              True) //\\ Q v FreeTemps.id
      |-- wp_operand tu ρ (Earrayloop_index level ty) Q.

    Axiom wp_init_arrayloop_init : forall oname level sz ρ (trg : ptr) src init ety ty Q,
          has_type_prop (Vn sz) (abi.size_t_type (genv_abi σ)) ->
          is_array_of ty ety ->
          wp_glval tu ρ src
                   (fun p free =>
                      Forall idxp,
                      trg |-> validR -*
                      _arrayloop_init (Rbind (localname.opaque oname) p
                                             (Rbind (localname.arrayloop_index level) idxp ρ))
                                      level trg init ety
                                      (trg |-> type_ptrR (Tarray ety sz) -* Q free)
                                      sz 0)
      |-- wp_init tu ρ (Tarray ety sz) trg
                    (Earrayloop_init oname src level sz init ty) Q.
    (** [wp_init_arrayloop_init_abi] is the axiom [wp_init_arrayloop_init] with the ABI from [GenvAbi]. *)
    Lemma wp_init_arrayloop_init_abi {info} {HA : GenvAbi σ info} : forall oname level sz ρ (trg : ptr) src init ety ty Q,
          has_type_prop (Vn sz) (abi.size_t_type info) ->
          is_array_of ty ety ->
          wp_glval tu ρ src
                   (fun p free =>
                      Forall idxp,
                      trg |-> validR -*
                      _arrayloop_init (Rbind (localname.opaque oname) p
                                             (Rbind (localname.arrayloop_index level) idxp ρ))
                                      level trg init ety
                                      (trg |-> type_ptrR (Tarray ety sz) -* Q free)
                                      sz 0)
      |-- wp_init tu ρ (Tarray ety sz) trg
                    (Earrayloop_init oname src level sz init ty) Q.
    Proof. destruct HA as [<-]. exact: wp_init_arrayloop_init. Qed.

    Axiom wp_lval_condition2 : Reduce (wp_cond2 wp_lval).
    Axiom wp_xval_condition2 : Reduce (wp_cond2 wp_xval).
    Axiom wp_operand_condition2 : Reduce (wp_cond2 wp_operand).

    (** The rule has two pointers: [p] is the common operand, and [addr] is the
        object that the conditional initializes. In
        <<
          C x = C(1) ?: C();
        >>
        <<C(1)>> is a temporary, which lives until the end of the
        full-expression, and the constructor call in the result moves it to
        <<x>>. With one pointer for both, a proof can own the common operand and
        the fields of <<x>> at the same address, which is a contradiction.

        As in [wp_init_condition], the type [ity] of the object can differ from
        the type [ty] of the expression, for example in qualifiers. *)
    Axiom wp_init_condition2 : forall tu ρ n ity ty addr common tst th el Q,
        wp_cond2_common tu ρ common (fun p free =>
           let ρ' := Rbind (localname.opaque n) p ρ in
           wp_test tu ρ' tst (fun c free'' =>
             let free := (free'' >*> free)%free in
             if c
             then wp_init tu ρ' ity addr th (fun free' => Q (free' >*> free))
             else wp_init tu ρ' ity addr el (fun free' => Q (free' >*> free))))
        |-- wp_init tu ρ ity addr (Eif2 n common tst th el ty) Q.

    (** ** Backing arrays of scalars

        <<f({1, 2, 3}, {1, 2, 3})>> creates two backing arrays of type
        <<const int[3]>>. A backing array is a potentially non-unique object
        (<https://eel.is/c++draft/intro.object#10.4>, P2752): when its elements
        are constant, the implementation can put it in read-only storage and
        give it the same address as another such array or a string literal.
        GCC 14 at <<-O2>> gives the two arrays above the same address. Thus the
        program must never get full ownership of such an array.

        This rule applies to every backing array of scalar elements, constant
        or not. It evaluates the elements [es] from left to right as operands,
        as [wp_initialize] does for one scalar. Then the abstract machine
        chooses the address [p] and a fraction [q], and gives [q] of a
        <<const>> array that holds the values, and [reference_to] for the
        array, which the constructor argument needs. The machine does not
        promise a fresh object, so two arrays with the same values can share
        [p]. If the elements are not constant, the array is a unique temporary,
        and a fraction of it is weaker than what the program owns.

        The lifetime of the backing array ends at the end of the
        full-expression (<https://eel.is/c++draft/dcl.init.list#6>), also when
        the implementation puts it in static storage. Thus the rule passes
        [FreeTemps.release (Tarray ety n) p q] to [Q]: at the end of the
        full-expression, [interp] takes back exactly [q], as [anyR].

        The constructor gets [p] through [Eopaque_ref 0], which refers to [p]
        in the region (as for [Earrayloop_init]). [Eopaque_ref 0] can hide an
        outer binding of the same name, but only inside the two arguments
        below, which do not refer to it.

        The typing premise checks the expression that [wp_init_initlist_std]
        evaluates, with [backing] in place of [Eopaque_ref 0]. *)
    Axiom wp_init_initlist_std_scalar :
      forall ρ cls (base : ptr) cv ty es aty vc aety (n : N) Q,
        let backing := Ematerialize_temp (Einitlist es None aty) vc in
        decompose_type ty = (cv, Tnamed cls) ->
        drop_qualifiers (drop_reference (type_of backing)) = Tarray aety n ->
        is_scalar_type aety = true ->
        lengthN es = n ->
        std_initlist_ctor_available tu cls aety = true ->
        (let ety := erase_qualifiers aety in
         let ctor_args arr := [Ecast Carray2ptr arr; Eint (Z.of_N n) (abi.size_t_type tu.(abi))] in
         [| decltype.of_expr
              (Econstructor (std_initlist_ctor tu.(abi) cls aety) (ctor_args backing) ty) = Some ty |] **
         wp_operands tu ρ es (fun vs free =>
           Forall (p : ptr) (q : Qp),
             reference_to (Tarray ety n) p -*
             p |-> arrayR ety (fun v => tptsto_fuzzyR ety (cQp.c q) v) vs -*
             wp_init tu (Rbind (localname.opaque 0) p ρ) ty base
               (Econstructor (std_initlist_ctor tu.(abi) cls aety)
                  (ctor_args (Eopaque_ref 0 (Tref (Tarray aety n)))) ty)
               (fun free' =>
                  Q (free' >*> FreeTemps.release (Tarray ety n) p q >*> free))))
      |-- wp_init tu ρ ty base (Einitlist_std backing ty) Q.

  End with_resolve__arrayloop.
End EXPR_RULES.

Module Type Expr
    (WPE : WPE_SIG)
    (CONST : CONST_SIG)
    (DESTROY : DESTROY_F WPE CONST)
    (INITIALIZERS : INITIALIZERS_F WPE CONST DESTROY)
    (CALL : CALL_F WPE CONST DESTROY INITIALIZERS) :=
  EXPR_DEFS WPE CONST DESTROY INITIALIZERS CALL
  <+ EXPR_RULES WPE CONST DESTROY INITIALIZERS CALL.

Declare Module E : Expr WPE const destroy initializers call.

Export E.

(** ** The common operand of <<?:>> ([Eif2]) *)

Lemma wp_cond2_common_frame `{Σ : cpp_logic} {σ : genv} tu ρ common Q Q' :
  Forall p free, Q p free -* Q' p free |--
  wp_cond2_common tu ρ common Q -* wp_cond2_common tu ρ common Q'.
Proof.
  iIntros "K". rewrite /wp_cond2_common. case: (valcat_of common) => /=.
  2: case: is_value_type; last by iIntros "H"; iDestruct (ERROR_elim with "H") as "[]".
  1,3: by iApply wp_glval_frame.
  by iApply wp_xval_frame.
Qed.

(** ** Rules derived from [EXPR_RULES] for constructor calls *)
Section derived_ctor_rules.
  Context `{Σ : cpp_logic} {resolve:genv}.
  Variables (tu : translation_unit) (ρ : region).

  #[local] Notation wp_init := (wp_init tu ρ).
  #[local] Notation interp := (interp tu).
  #[local] Notation wp_args := (wp_args tu ρ).
  #[local] Notation is_plain_class := (is_plain_class tu).

  (** [wp_init_constructor] for a class with virtual bases, with the class
      found in [tu]. *)
  Lemma wp_init_constructor_vstruct : forall cls ty cv (this : ptr) cnd es Q vs,
    decompose_type ty = (cv, Tnamed cls) ->
    tu.(types) !! cls = Some (Gvstruct vs) ->
    wp_init_complete_vstruct tu ρ cls vs cv this cnd es Q
    |-- wp_init ty this (Econstructor cnd es ty) Q.
  Proof.
    intros * Hty Hg. rewrite -wp_init_models. iIntros "P #M".
    iDestruct (observe [| tu ⊧ resolve |] with "M") as %Hσ.
    iApply wp_init_constructor; first done.
    by rewrite (glob_def_genv_compat_vstruct (Hσ:=Hσ) _ Hg).
  Qed.

  Lemma wp_init_constructor_plain : forall cls ty cv (this : ptr) cnd es Q,
    decompose_type ty = (cv, Tnamed cls) ->
    is_plain_class cls = true ->
         match type_of_ctor tu cnd with
         | Some ctor_type =>
           match marg_types ctor_type with
           | Some arg_types =>
              letI* _, argps, ifree, free := wp_args evaluation_order.nd nil arg_types es in
              |> (this |-> tblockR (Tnamed cls) 1$m -*
                 letI* resultp := wp_fptr ctor_type (_global cnd) (this :: argps) in
                 letI* := interp ifree in
                  resultp |-> primR Tvoid 1$m Vvoid **
                  let Q := Q free in
                  if q_const cv
                  then wp_make_const tu this (Tnamed cls) Q
                  else Q)
           | _ => False
           end
         | _ => ERROR ("Constructor not found.", cnd)
         end
    |-- wp_init ty this (Econstructor cnd es ty) Q.
  Proof.
    intros * Hty Hcls. rewrite -wp_init_models. iIntros "P #M".
    iDestruct (observe [| tu ⊧ resolve |] with "M") as %Hσ.
    iApply wp_init_constructor; first done.
    rewrite /is_plain_class in Hcls.
    destruct (tu.(types) !! cls) as [[]|] eqn:Hg; rewrite Hg in Hcls; try done.
    - by rewrite (glob_def_genv_compat_union (Hσ:=Hσ) _ Hg).
    - by rewrite (glob_def_genv_compat_struct (Hσ:=Hσ) _ Hg).
    - by rewrite (glob_def_genv_compat_opaque (Hσ:=Hσ) _ Hg).
  Qed.

  Lemma wp_init_inherited_constructor_plain : forall cls ty cv (this : ptr) cnd vars Q,
    decompose_type ty = (cv, Tnamed cls) ->
    is_plain_class cls = true ->
         match type_of_ctor tu cnd with
         | Some ctor_type =>
           match marg_types ctor_type with
           | Some arg_types =>
              |> (this |-> tblockR (Tnamed cls) 1$m -*
                 letI* resultp := wp_fptr ctor_type (_global cnd) (this :: List.map (_local ρ) vars) in
                  resultp |-> primR Tvoid 1$m Vvoid **
                  let Q := Q FreeTemps.id in
                  if q_const cv
                  then wp_make_const tu this (Tnamed cls) Q
                  else Q)
           | _ => False
           end
         | _ => ERROR ("Constructor not found.", cnd)
         end
    |-- wp_init ty this (Einherited_constructor cnd vars ty) Q.
  Proof.
    intros * Hty Hcls. rewrite -wp_init_models. iIntros "P #M".
    iDestruct (observe [| tu ⊧ resolve |] with "M") as %Hσ.
    iApply wp_init_inherited_constructor; first done.
    rewrite /is_plain_class in Hcls.
    destruct (tu.(types) !! cls) as [[]|] eqn:Hg; rewrite Hg in Hcls; try done.
    - by rewrite (glob_def_genv_compat_union (Hσ:=Hσ) _ Hg).
    - by rewrite (glob_def_genv_compat_struct (Hσ:=Hσ) _ Hg).
    - by rewrite (glob_def_genv_compat_opaque (Hσ:=Hσ) _ Hg).
  Qed.
End derived_ctor_rules.

Export cfrac.
