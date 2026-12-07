(*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)

(** * An abstract machine for the BRiCk AST

This file is a port to Rocq of the operational semantics of
<https://github.com/SkyLabsAI/brick-lean> ([BRiCk/Model/Machine.lean]).

The machine is a CEK machine. A configuration is a [focus] (the expression or
statement that runs, or a result) and a stack of [frame]s. The state is the
memory. There are no evaluation contexts and no runtime forms in the AST.

Conventions (the same as in the Lean port):

- Undefined behavior is a configuration without a step (the configuration is
  stuck).
- A form that the machine does not support, an ill-typed AST and resource
  exhaustion are silent loops. Thus, each rule of the logic for such a form
  holds vacuously, and adequacy says nothing about these executions.
- The orders that C++ does not specify are nondeterministic steps.

The function [plan] gives the next [action] of each configuration. The step
relation [mstep] is the interpretation of that action. Thus, [plan] is total
by construction, and it computes on a concrete AST.

The memory is abstract ([MachineMem]). The file [state_interp.v] gives the
laws that connect it to the points-to predicates of the logic.
*)

Require Import iris.program_logic.language.

Require Import skylabs.lang.cpp.logic.

#[local] Set Printing Coercions.
#[local] Open Scope free_scope.

(** ** The memory interface *)

(**
[MachineMem] is the memory of the machine, with the operations that the
machine uses. All operations are relations: an operation without a result
has no step.

- [mem_load σ m ty p v]: the scalar object of type [ty] at [p] holds [v].
- [mem_store σ m ty c p v m']: [m'] is [m] after the store of [v] to the
  scalar object of type [ty] at [p]. If [c] is [true], the store is the
  initialization of a <<const>> object.
- [mem_alloc σ m ty p m']: [m'] is [m] with a new uninitialized object of type
  [ty] at [p].
- [mem_free σ m ty p m']: [m'] is [m] without the object of type [ty] at [p].
- [mem_binop]: the binary operators whose result depends on the memory
  (pointer comparison and pointer arithmetic).
- [mem_code σ p o]: the code of the function, method, constructor or
  destructor [o] is at [p].
*)
Class MachineMem : Type :=
{ mem : Type
; mem_load : genv -> mem -> Rtype -> ptr -> val -> Prop
; mem_store : genv -> mem -> Rtype -> bool -> ptr -> val -> mem -> Prop
; mem_alloc : genv -> mem -> Rtype -> ptr -> mem -> Prop
; mem_free : genv -> mem -> Rtype -> ptr -> mem -> Prop
; mem_binop : genv -> mem -> translation_unit -> BinOp ->
    type -> type -> type -> val -> val -> val -> Prop
; mem_code : genv -> ptr -> ObjValue -> Prop }.

(** ** Configurations *)

(** The mode in which an expression is evaluated. *)
Variant vcat : Set := VCl | VCx | VCo.

(** The result of a computation. *)
Variant res : Type :=
| Rval (v : val) (free : FreeTemps.t)
  (* ^^ the value of an operand, and its temporaries *)
| Rloc (p : ptr) (free : FreeTemps.t)
  (* ^^ the location of a glvalue, and its temporaries *)
| Rtemps (free : FreeTemps.t)
  (* ^^ a finished initialization, or a discarded value: only temporaries *)
| Rstmt (rt : ReturnType)
  (* ^^ the outcome of a statement *)
| Renv (ρ : region) (free : FreeTemps.t)
  (* ^^ the result of declarations: the new region and the declared objects *)
| Robj (p : ptr)
  (* ^^ the result object of a function call *)
| Rdone.
  (* ^^ the end of a destruction *)

(** The operation on the results of two operands. *)
Variant op2 : Type :=
| Obinop (tu : translation_unit) (o : BinOp) (t1 t2 t : type)
| Oassign (ty : type).

Inductive focus : Type :=
| Feval (vc : vcat) (tu : translation_unit) (ρ : region) (e : Expr)
| Fdiscard (tu : translation_unit) (ρ : region) (e : Expr)
| Finitialize (tu : translation_unit) (ρ : region) (qty : type) (p : ptr) (e : Expr)
| Finit (tu : translation_unit) (ρ : region) (ty : type) (p : ptr) (e : Expr)
  (* ^^ the initialization of an aggregate or of a class object ([wp_init]).
     The machine does not support it. *)
| Fexec (tu : translation_unit) (ρ : region) (s : Stmt)
| Fblock (tu : translation_unit) (ρ : region) (ss : list Stmt)
| Fdecls (tu : translation_unit) (ρ : region) (ds : list VarDecl) (acc : FreeTemps.t)
| Fdecl (tu : translation_unit) (ρ : region) (d : VarDecl)
| Ffree (tu : translation_unit) (free : FreeTemps.t)
| Fapply2 (o : op2) (r1 r2 : res) (free : FreeTemps.t)
| Fcall (ft : type) (fp : ptr) (args : list ptr)
| Fret (r : res)
| Floop.

Inductive frame : Type :=
(* expressions *)
| KFl2r (ty : type)
| KFunop (tu : translation_unit) (o : UnOp) (t1 t : type)
| KF2fst (left_first : bool) (second : focus) (o : op2)
| KF2snd (left_first : bool) (r1 : res) (o : op2)
| KFseqand (ty1 ty2 : type) (tu : translation_unit) (ρ : region) (e2 : Expr)
| KFseqor (ty1 ty2 : type) (tu : translation_unit) (ρ : region) (e2 : Expr)
| KFtobool (ty : type) (free1 : FreeTemps.t)
| KFcomma (vc : vcat) (tu : translation_unit) (ρ : region) (e2 : Expr)
| KFaddfree (free1 : FreeTemps.t)
| KFdiscard
| KFaddrof
| KFderef
| KFcond (vc : vcat) (ty : type) (tu : translation_unit) (ρ : region) (th el : Expr)
| KFclean (tu : translation_unit)
| KFint2bool (ty : type)
| KFptr2bool
| KFintegral (tu : translation_unit) (from to : type)
| KFfloat (tu : translation_unit) (from to : type)
| KFconst (v : val)
| KFinit_store (ty : type) (c : bool) (p : ptr)
(* destruction *)
| KFret (r : res)
| KFthen (f : focus)
(* statements *)
| KFexpr (tu : translation_unit)
| KFif (ty : type) (tu : translation_unit) (ρ : region) (thn els : Stmt)
| KFseq (tu : translation_unit) (ρ : region) (ss : list Stmt)
| KFdecls (tu : translation_unit) (ds : list VarDecl) (acc : FreeTemps.t)
| KFdecl (tu : translation_unit) (ρ : region) (free : FreeTemps.t)
| KFdecl_block (tu : translation_unit) (ss : list Stmt)
| KFscope (tu : translation_unit) (free : FreeTemps.t)
| KFloop (tu : translation_unit) (ρ : region) (s : Stmt)
| KFreturn (tu : translation_unit) (p : ptr)
| KFdo (tu : translation_unit) (ρ : region) (test : Expr)
  (* ^^ after the body of a <<do>> loop: the test *)
| KFfor (tu : translation_unit) (ρ : region) (incr : option Expr)
  (* ^^ after the body of a <<for>> loop: the increment *)
| KFfor_decl (tu : translation_unit) (test incr : option Expr) (body : Stmt)
  (* ^^ after the condition declaration of a <<for>> loop: the body *)
(* functions *)
| KFcall (ret : type).

Definition cfg : Type := focus * list frame.

(** ** Actions *)

Section with_mem.
  Context {MM : MachineMem}.

  (**
  The next action of a configuration.

  - [Atau c]: a silent step to [c].
  - [Achoice c1 c2]: a silent step to [c1] or to [c2].
  - [Apure P]: a silent step to each [c] such that [P c].
  - [Amem P]: a silent step to each [c] such that [P m c], where [m] is the
    memory.
  - [Aload ty p k]: a step to [k v], where [v] is the value of the scalar of
    type [ty] at [p].
    TODO: the load of an uninitialized object must have no step. The logic
    cannot show [v <> Vundef] from [has_type_prop v ty] for each scalar type
    (see [has_type_prop_not_vundef] in [semantics/values.v]). Thus, the
    machine does not make this check.
  - [Astore ty c p v c']: the store of [v], then [c'].
  - [Aalloc ty k]: the allocation of an object of type [ty] at some [p], then
    [k p]. The allocation can also fail; then the machine loops.
  - [Afree ty p c']: the deallocation of the object, then [c'].
  - [Aassume φ c]: a step to [c] if [φ] holds, and a loop if not. This is
    for the properties that hold for each well-typed AST.
  - [Aloop]: a loop.
  - [Astuck]: no step.
  - [Avalue]: the configuration is a result.
  *)
  Variant action : Type :=
  | Atau (c : cfg)
  | Achoice (c1 c2 : cfg)
  | Apure (P : cfg -> Prop)
  | Amem (P : mem -> cfg -> Prop)
  | Aload (ty : type) (p : ptr) (k : val -> cfg)
  | Astore (ty : type) (c : bool) (p : ptr) (v : val) (c' : cfg)
  | Aalloc (ty : type) (k : ptr -> cfg)
  | Afree (ty : type) (p : ptr) (c' : cfg)
  | Aassume (φ : Prop) (c : cfg)
  | Aloop
  | Astuck
  | Avalue.

  (** The temporaries of a result. *)
  Definition res_free (r : res) : FreeTemps.t :=
    match r with
    | Rval _ free | Rloc _ free | Rtemps free | Renv _ free => free
    | _ => 1
    end.

  (** The two types are equal up to qualifiers. *)
  Definition ty_eq (t1 t2 : type) : bool :=
    bool_decide (erase_qualifiers t1 = erase_qualifiers t2).

  (** The type is a pointer type, up to qualifiers. *)
  Definition is_ptr_type (t : type) : bool :=
    if drop_qualifiers t is Tptr _ then true else false.

  (** The type is a floating-point type, up to qualifiers. *)
  Definition is_float_type (t : type) : bool :=
    if drop_qualifiers t is Tfloat_ _ then true else false.

  (**
  The static checks on an expression that the machine evaluates in the mode
  [vc]. The machine loops on an expression that fails its check. Each check
  holds for a well-typed AST. The checks give the typing facts that the
  rules [wp_operand_well_typed], [wp_lval_well_typed] and
  [wp_xval_well_typed] need: the type of the expression ([type_of]) agrees
  with the type that the rule for the expression uses.
  *)
  Definition static_ok (vc : vcat) (e : Expr) : bool :=
    match vc , e with
    | VCo , Eint _ ty => ty_eq (type_of e) ty && nonptr_prim_type ty
    | VCo , Echar _ ty => ty_eq (type_of e) ty && nonptr_prim_type ty
    | VCo , Eunop _ _ ty => ty_eq (type_of e) ty && nonptr_prim_type ty
    | VCo , Ebinop _ _ _ ty => ty_eq (type_of e) ty && nonptr_prim_type ty
    | VCo , Ecast Cl2r e' => ty_eq (type_of e) (type_of e')
    | VCo , Ecast Cint2bool _ | VCo , Ecast Cptr2bool _
    | VCo , Ecast Cfloat2bool _ => ty_eq (type_of e) Tbool
    | VCo , Ecast (Cintegral t) _ | VCo , Ecast (Cfloat2int t) _ =>
        ty_eq (type_of e) t && nonptr_prim_type t
    | VCo , Ecast (Cint2float t) _ | VCo , Ecast (Cfloat t) _ =>
        ty_eq (type_of e) t && is_float_type t
    | VCo , Ecast (Cnull2ptr t) _ => ty_eq (type_of e) t
    | VCo , Ecast C2void _ => ty_eq (type_of e) Tvoid
    | VCo , Ecast (Cbitcast t) e' =>
        (* Bit casts in C++ convert between pointer types. *)
        ty_eq (type_of e) t && is_ptr_type t && is_ptr_type (type_of e')
    | VCo , Eimplicit_init t => ty_eq (type_of e) t
    | VCo , Ecast Cuser e' | VCo , Ecast (Cctor _) e'
    | VCo , Eexplicit_cast _ _ e' => ty_eq (type_of e) (type_of e')
    | VCl , Evar _ ty =>
        match drop_qualifiers ty with
        | Tref rty | Trv_ref rty => ty_eq (type_of e) rty
        | _ => ty_eq (type_of e) ty
        end
    | VCl , Eglobal _ ty =>
        match drop_qualifiers ty with
        | Tref rty | Trv_ref rty => ty_eq (type_of e) rty
        | _ => ty_eq (type_of e) ty
        end
    | VCo , Eaddrof e' => ty_eq (type_of e) (Tptr (type_of e'))
    | VCo , Ecast (Cnoop t) e' => ty_eq (type_of e) t && ty_eq t (type_of e')
    | VCl , Ecast (Cnoop (Tref t)) _ | VCx , Ecast (Cnoop (Trv_ref t)) _ =>
        ty_eq (type_of e) t
    | VCo , Esizeof _ _ | VCo , Ealignof _ _ => ty_eq (type_of e) Tsize_t
    | _ , Eif _ th el _ => ty_eq (type_of e) (type_of th) && ty_eq (type_of e) (type_of el)
    | _ , _ => true
    end.

  #[global] Arguments static_ok : simpl never.

  Definition glval_cat (e : Expr) : option vcat :=
    match valcat_of e with
    | Lvalue => Some VCl
    | Xvalue => Some VCx
    | Prvalue => None
    end.

  (** The type at which a scalar object of declared type [ty] is stored, and
      its constness. [None] if [ty] is not the type of a scalar object that
      the machine supports. Volatile objects are not supported. *)
  Definition scalar_type (qty : type) : option (type * bool) :=
    let '(cv, ty) := decompose_type qty in
    if q_volatile cv then None else
    match ty with
    | Tptr _ | Tmember_pointer _ _ | Tbool | Tnum _ _ | Tchar_ _ | Tenum _
    | Tfloat_ _ | Tnullptr => Some (erase_qualifiers ty, q_const cv)
    | _ => None
    end.

  (** The evaluation of two computations in the order [eo]: the first focus
      gives the left result. *)
  Definition plan2 (eo : evaluation_order.t) (f1 f2 : focus) (o : op2)
      (K : list frame) : action :=
    let lf := (f1, KF2fst true f2 o :: K) in
    let rf := (f2, KF2fst false f1 o :: K) in
    match eo with
    | evaluation_order.nd => Achoice lf rf
    | evaluation_order.l_nd => Atau lf
    | evaluation_order.rl => Atau rf
    end.

  (** *** Primitive operations on machine values

      A machine value [w] of type [ty] represents each value [v] of the logic
      such that [val_related ty v w]: a byte can be [Vraw] or [Vint]. Thus, a
      primitive operation applies to the values that [w] represents. *)
  Definition m_truth (σ : genv) (ty : type) (w : val) (b : bool) : Prop :=
    exists v, val_related (σ:=σ) ty v w /\ is_true v = Some b.

  Definition m_unop (σ : genv) (tu : translation_unit) (o : UnOp) (t1 t : type)
      (w v' : val) : Prop :=
    exists v, val_related (σ:=σ) t1 v w /\ eval_unop (σ:=σ) tu o t1 t v v'.

  Definition m_binop (σ : genv) (m : mem) (tu : translation_unit) (o : BinOp)
      (t1 t2 t : type) (w1 w2 v' : val) : Prop :=
    exists v1 v2,
      val_related (σ:=σ) t1 v1 w1 /\ val_related (σ:=σ) t2 v2 w2 /\
      (eval_binop_pure (σ:=σ) tu o t1 t2 t v1 v2 v' \/
       mem_binop σ m tu o t1 t2 t v1 v2 v').

  Definition int2bool (v : val) : option bool :=
    match v with
    | Vint n => Some (bool_decide (n <> 0))
    | Vchar n => Some (bool_decide (n <> 0)%N)
    | _ => None
    end.

  Definition m_int2bool (σ : genv) (ty : type) (w : val) (b : bool) : Prop :=
    exists v, val_related (σ:=σ) ty v w /\ int2bool v = Some b.

  Definition m_integral (σ : genv) (tu : translation_unit) (from to : type)
      (w v' : val) : Prop :=
    exists v, val_related (σ:=σ) from v w /\
      enum_conv_ok tu from to v /\ conv_int (σ:=σ) tu from to v v'.

  (** The conversions from and to floating-point types. The check
      [enum_conv_ok] is for [Cfloat2int] to an enumeration; for the other
      targets it holds. *)
  Definition m_float (σ : genv) (tu : translation_unit) (from to : type)
      (w v' : val) : Prop :=
    exists v, val_related (σ:=σ) from v w /\
      conv_float (σ:=σ) tu from to v v' /\ enum_conv_ok tu to to v'.

  (** [truth σ ty w k]: the conversion to [bool] of the machine value [w] of
      an operand of type [ty]. *)
  Definition truth (σ : genv) (ty : type) (w : val) (k : bool -> cfg) : action :=
    Apure (fun c' => exists b, m_truth σ ty w b /\ c' = k b).

  (** The body of a <<for>> loop with its test ([for_body_unroll]). *)
  Definition for_body (test : option Expr) (body : Stmt) : Stmt :=
    match test with
    | None => body
    | Some test => Sif None None test body Sbreak
    end.

  Section plan.
    Context (σ : genv).

    Definition plan_operand (tu : translation_unit) (ρ : region) (e : Expr)
        (K : list frame) : action :=
      match e with
      | Eint n ty =>
          Aassume (has_type_prop (Vint n) (drop_qualifiers ty))
            (Fret (Rval (Vint n) 1), K)
      | Echar c ty =>
          Aassume (has_type_prop (Vchar c) (drop_qualifiers ty))
            (Fret (Rval (Vchar c) 1), K)
      | Ebool b => Atau (Fret (Rval (Vbool b) 1), K)
      | Enull => Atau (Fret (Rval (Vptr nullptr) 1), K)
      | Ecast Cl2r e =>
          match glval_cat e with
          | Some vc => Atau (Feval vc tu ρ e, KFl2r (erase_qualifiers (type_of e)) :: K)
          | None => Aloop
          end
      | Ecast Cint2bool e => Atau (Feval VCo tu ρ e, KFint2bool (type_of e) :: K)
      | Ecast Cptr2bool e => Atau (Feval VCo tu ρ e, KFptr2bool :: K)
      | Ecast (Cintegral t) e => Atau (Feval VCo tu ρ e, KFintegral tu (type_of e) t :: K)
      | Ecast Cfloat2bool e => Atau (Feval VCo tu ρ e, KFfloat tu (type_of e) Tbool :: K)
      | Ecast (Cfloat2int t) e | Ecast (Cint2float t) e | Ecast (Cfloat t) e =>
          Atau (Feval VCo tu ρ e, KFfloat tu (type_of e) t :: K)
      | Ecast (Cnull2ptr _) e => Atau (Fdiscard tu ρ e, KFconst (Vptr nullptr) :: K)
      | Ecast C2void e => Atau (Fdiscard tu ρ e, KFconst Vundef :: K)
      | Ecast (Cbitcast _) e => Atau (Feval VCo tu ρ e, K)
      | Ecast Cuser e | Ecast (Cctor _) e | Eexplicit_cast _ _ e =>
          Atau (Feval VCo tu ρ e, K)
      | Eimplicit_init t =>
          match zero_init_val tu t with
          | Some v => Atau (Fret (Rval v 1), K)
          | None => Aloop
          end
      | Eunop o e ty =>
          Atau (Feval VCo tu ρ e,
                KFunop tu o (drop_qualifiers (type_of e)) (drop_qualifiers ty) :: K)
      | Ebinop o e1 e2 ty =>
          match to_operator o with
          | Some oo =>
              plan2 (evaluation_order.order_of (language_version tu) oo)
                (Feval VCo tu ρ e1) (Feval VCo tu ρ e2)
                (Obinop tu o (drop_qualifiers (type_of e1)) (drop_qualifiers (type_of e2))
                   (drop_qualifiers ty)) K
          | None => Aloop
          end
      | Eaddrof e => Atau (Feval VCl tu ρ e, KFaddrof :: K)
      | Eseqand e1 e2 =>
          Atau (Feval VCo tu ρ e1, KFseqand (type_of e1) (type_of e2) tu ρ e2 :: K)
      | Eseqor e1 e2 =>
          Atau (Feval VCo tu ρ e1, KFseqor (type_of e1) (type_of e2) tu ρ e2 :: K)
      | Ecomma e1 e2 => Atau (Fdiscard tu ρ e1, KFcomma VCo tu ρ e2 :: K)
      | Eif tst th el _ =>
          Atau (Feval VCo tu ρ tst, KFcond VCo (type_of tst) tu ρ th el :: K)
      | Eimplicit e => Atau (Feval VCo tu ρ e, K)
      | Eandclean e => Atau (Feval VCo tu ρ e, KFclean tu :: K)
      | Ecast (Cnoop _) e => Atau (Feval VCo tu ρ e, K)
      | Eenum_const gn id =>
          (* The value of the initializer, without access to local variables.
             The temporaries are destroyed at once. *)
          match tu.(types) !! Nenum_const gn id with
          | Some (Gconstant t (Some e)) =>
              if bool_decide (t = Tenum gn) && ty_eq (type_of e) t then
                Atau (Feval VCo tu (Remp None None (Tenum gn)) e, KFclean tu :: K)
              else Aloop
          | _ => Aloop
          end
      | Esizeof ety _ =>
          match size_of σ (drop_reference (match ety with inl t => t | inr e => type_of e end)) with
          | Some n =>
              (* A size that is not a value of <<size_t>> is undefined behavior. *)
              Apure (fun c' => has_type_prop (Vn n) Tsize_t /\ c' = (Fret (Rval (Vn n) 1), K))
          | None => Aloop
          end
      | Ealignof ety _ =>
          match align_of (σ:=σ) (drop_reference (match ety with inl t => t | inr e => type_of e end)) with
          | Some n =>
              Apure (fun c' => has_type_prop (Vn n) Tsize_t /\ c' = (Fret (Rval (Vn n) 1), K))
          | None => Aloop
          end
      | _ => Aloop
      end.

    Definition plan_lval (tu : translation_unit) (ρ : region) (e : Expr)
        (K : list frame) : action :=
      match e with
      | Evar x ty =>
          match get_location ρ x with
          | Some p =>
              match drop_qualifiers ty with
              | Tref rty | Trv_ref rty =>
                  Aload (Tref (erase_qualifiers rty)) p (fun w =>
                    match w with
                    | Vptr r => (Fret (Rloc r 1), K)
                    | _ => (Floop, K)
                    end)
              | _ => Atau (Fret (Rloc p 1), K)
              end
          | None => Aloop
          end
      | Ederef e _ => Atau (Feval VCo tu ρ e, KFderef :: K)
      | Eassign l r ty =>
          (* A well-typed assignment stores a value of the type of the object. *)
          if bool_decide (erase_qualifiers (type_of r) = erase_qualifiers ty) then
            plan2 (evaluation_order.order_of (language_version tu) OOEqual)
              (Feval VCl tu ρ l) (Feval VCo tu ρ r) (Oassign (erase_qualifiers ty)) K
          else Aloop
      | Ecomma e1 e2 => Atau (Fdiscard tu ρ e1, KFcomma VCl tu ρ e2 :: K)
      | Eif tst th el _ =>
          Atau (Feval VCo tu ρ tst, KFcond VCl (type_of tst) tu ρ th el :: K)
      | Eimplicit e => Atau (Feval VCl tu ρ e, K)
      | Eandclean e => Atau (Feval VCl tu ρ e, KFclean tu :: K)
      | Eglobal x ty =>
          let p := _global (resolve:=σ) x in
          match drop_qualifiers ty with
          | Tref rty | Trv_ref rty =>
              Aload (Tref (erase_qualifiers rty)) p (fun w =>
                match w with
                | Vptr r => (Fret (Rloc r 1), K)
                | _ => (Floop, K)
                end)
          | _ => Atau (Fret (Rloc p 1), K)
          end
      | Ecast (Cnoop (Tref _)) e =>
          match glval_cat e with
          | Some vc => Atau (Feval vc tu ρ e, K)
          | None => Aloop
          end
      | _ => Aloop
      end.

    Definition plan_xval (tu : translation_unit) (ρ : region) (e : Expr)
        (K : list frame) : action :=
      match e with
      | Ecomma e1 e2 => Atau (Fdiscard tu ρ e1, KFcomma VCx tu ρ e2 :: K)
      | Eif tst th el _ =>
          Atau (Feval VCo tu ρ tst, KFcond VCx (type_of tst) tu ρ th el :: K)
      | Eimplicit e => Atau (Feval VCx tu ρ e, K)
      | Eandclean e => Atau (Feval VCx tu ρ e, KFclean tu :: K)
      | Ecast (Cnoop (Trv_ref _)) e =>
          match glval_cat e with
          | Some vc => Atau (Feval vc tu ρ e, K)
          | None => Aloop
          end
      | _ => Aloop
      end.

    (** This follows [wp_discard]. *)
    Definition plan_discard (tu : translation_unit) (ρ : region) (e : Expr)
        (K : list frame) : action :=
      match valcat_of e with
      | Lvalue =>
          if is_bf_glvalue e then Aloop
          else Atau (Feval VCl tu ρ e, KFdiscard :: K)
      | Prvalue =>
          if is_value_type (type_of e) then Atau (Feval VCo tu ρ e, KFdiscard :: K)
          else Aloop
      | Xvalue =>
          if is_bf_glvalue e then Aloop
          else Atau (Feval VCx tu ρ e, KFdiscard :: K)
      end.

    (** This follows [wp_initialize], for scalar objects only. *)
    Definition plan_initialize (tu : translation_unit) (ρ : region) (qty : type)
        (p : ptr) (e : Expr) (K : list frame) : action :=
      match scalar_type qty with
      | Some (ty, c) =>
          (* A well-typed initializer has the type of the object. *)
          if bool_decide (erase_qualifiers (type_of e) = ty) then
            Atau (Feval VCo tu ρ e, KFinit_store ty c p :: K)
          else Aloop
      | None => Aloop
      end.

    (** This follows [interp] and [destroy_val], for scalar objects only. *)
    Definition plan_free (tu : translation_unit) (free : FreeTemps.t)
        (K : list frame) : action :=
      match free with
      | FreeTemps.id => Atau (Fret Rdone, K)
      | FreeTemps.seq f g => Atau (Ffree tu f, KFthen (Ffree tu g) :: K)
      | FreeTemps.par f g =>
          Achoice (Ffree tu (FreeTemps.seq f g), K) (Ffree tu (FreeTemps.seq g f), K)
      | FreeTemps.delete _ qty p =>
          match scalar_type qty with
          | Some (ty, _) => Afree ty p (Fret Rdone, K)
          | None => Aloop
          end
      | FreeTemps.delete_va _ _ => Aloop
      | FreeTemps.release _ _ _ => Aloop
      end.

    (** This follows [wp_decl_var]. *)
    Definition plan_decl (tu : translation_unit) (ρ : region) (d : VarDecl)
        (K : list frame) : action :=
      match d with
      | Dvar x qty init =>
          match scalar_type qty with
          | Some (ty, c) =>
              match init with
              | Some e =>
                  Aalloc ty (fun p =>
                    let ρ' := Rbind x p ρ in
                    (Finitialize tu ρ' qty p e,
                     KFdecl tu ρ' (FreeTemps.delete (Some x) qty p) :: K))
              | None =>
                  if c then Aloop
                  else Aalloc ty (fun p =>
                    (Fret (Renv (Rbind x p ρ) (FreeTemps.delete (Some x) qty p)), K))
              end
          | None => Aloop
          end
      | _ => Aloop
      end.

    Definition plan_stmt (tu : translation_unit) (ρ : region) (s : Stmt)
        (K : list frame) : action :=
      match s with
      | Sseq ss => Atau (Fblock tu ρ ss, K)
      | Sexpr e => Atau (Fdiscard tu ρ e, KFexpr tu :: K)
      | Sattr _ s => Atau (Fexec tu ρ s, K)
      | Sif init decl e thn els =>
          match pre_stmt init decl with
          | None => Atau (Feval VCo tu ρ e, KFif (type_of e) tu ρ thn els :: K)
          | Some ss => Atau (Fexec tu ρ (Sseq (ss ++ [Sif None None e thn els])), K)
          end
      | Swhile decl test body =>
          Atau (Fexec tu ρ (Sif None decl test body Sbreak), KFloop tu ρ s :: K)
      (* This follows [wp_do_unroll]. *)
      | Sdo body test => Atau (Fexec tu ρ body, KFdo tu ρ test :: KFloop tu ρ s :: K)
      (* This follows [wp_for_init] and [wp_for_unroll]. *)
      | Sfor (Some init) decl test incr body =>
          Atau (Fexec tu ρ (Sseq [init; Sfor None decl test incr body]), K)
      | Sfor None None test incr body =>
          Atau (Fexec tu ρ (for_body test body), KFfor tu ρ incr :: KFloop tu ρ s :: K)
      | Sfor None (Some d) test incr body =>
          Atau (Fdecl tu ρ d, KFfor_decl tu test incr body :: KFloop tu ρ s :: K)
      | Sreturn None =>
          match drop_qualifiers (get_return_type ρ) with
          | Tvoid => Atau (Fret (Rstmt ReturnVoid), K)
          | _ => Aloop
          end
      | Sreturn (Some e) =>
          let rty := get_return_type ρ in
          match scalar_type rty with
          | Some (ty, _) =>
              Aalloc ty (fun p => (Finitialize tu ρ rty p e, KFreturn tu p :: K))
          | None => Aloop
          end
      | Sbreak => Atau (Fret (Rstmt Break), K)
      | Scontinue => Atau (Fret (Rstmt Continue), K)
      (* A label has no effect when the statement is reached in sequence
         ([wp_labeled]). The machine does not support <<goto>>. *)
      | Slabeled _ s => Atau (Fexec tu ρ s, K)
      (* This follows [wp_case] and [wp_default]. The machine does not
         support <<switch>>. *)
      | Scase _ | Sdefault => Atau (Fret (Rstmt Normal), K)
      | _ => Aloop
      end.

    (** This follows [wp_block]. Labels and <<goto>> are not supported. *)
    Definition plan_block (tu : translation_unit) (ρ : region) (ss : list Stmt)
        (K : list frame) : action :=
      match ss with
      | nil => Atau (Fret (Rstmt Normal), K)
      | s :: ss' =>
          match stmt_decl s with
          | Some ds => Atau (Fdecls tu ρ ds 1, KFdecl_block tu ss' :: K)
          | None => Atau (Fexec tu ρ s, KFseq tu ρ ss' :: K)
          end
      end.

    Definition plan_apply2 (o : op2) (r1 r2 : res) (free : FreeTemps.t)
        (K : list frame) : action :=
      match o , r1 , r2 with
      | Obinop tu o t1 t2 t , Rval w1 _ , Rval w2 _ =>
          Amem (fun m c' => exists v',
            m_binop σ m tu o t1 t2 t w1 w2 v' /\ c' = (Fret (Rval v' free), K))
      | Oassign ty , Rloc p _ , Rval w _ =>
          match scalar_type ty with
          | Some (ty, _) => Astore ty false p w (Fret (Rloc p free), K)
          | None => Aloop
          end
      | _ , _ , _ => Aloop
      end.

    (** The delivery of the result [r] to the frame [fr]. *)
    Definition plan_ret (r : res) (fr : frame) (K : list frame) : action :=
      match fr , r with
      | KFl2r ty , Rloc p free =>
          Aload ty p (fun w => (Fret (Rval w free), K))
      | KFunop tu o t1 t , Rval w free =>
          Apure (fun c' => exists v',
            m_unop σ tu o t1 t w v' /\ c' = (Fret (Rval v' free), K))
      | KF2fst lf second o , r1 => Atau (second, KF2snd lf r1 o :: K)
      | KF2snd lf r1 o , r2 =>
          (* [r1] is the result of the first evaluation. *)
          let free := res_free r2 >*> res_free r1 in
          if lf then Atau (Fapply2 o r1 r2 free, K)
          else Atau (Fapply2 o r2 r1 free, K)
      | KFseqand ty1 ty2 tu ρ e2 , Rval w free1 =>
          truth σ ty1 w (fun b =>
            if b then (Feval VCo tu ρ e2, KFtobool ty2 free1 :: K)
            else (Fret (Rval (Vbool false) free1), K))
      | KFseqor ty1 ty2 tu ρ e2 , Rval w free1 =>
          truth σ ty1 w (fun b =>
            if b then (Fret (Rval (Vbool true) free1), K)
            else (Feval VCo tu ρ e2, KFtobool ty2 free1 :: K))
      | KFtobool ty free1 , Rval w free2 =>
          truth σ ty w (fun b => (Fret (Rval (Vbool b) (free2 >*> free1)), K))
      | KFcomma vc tu ρ e2 , Rtemps free1 =>
          Atau (Feval vc tu ρ e2, KFaddfree free1 :: K)
      | KFaddfree free1 , Rval v free2 => Atau (Fret (Rval v (free2 >*> free1)), K)
      | KFaddfree free1 , Rloc p free2 => Atau (Fret (Rloc p (free2 >*> free1)), K)
      | KFdiscard , Rval _ free => Atau (Fret (Rtemps free), K)
      | KFdiscard , Rloc _ free => Atau (Fret (Rtemps free), K)
      | KFaddrof , Rloc p free => Atau (Fret (Rval (Vptr p) free), K)
      | KFderef , Rval (Vptr p) free => Atau (Fret (Rloc p free), K)
      | KFcond vc ty tu ρ th el , Rval w free =>
          truth σ ty w (fun b =>
            (Feval vc tu ρ (if b then th else el), KFaddfree free :: K))
      | KFclean tu , Rval v free => Atau (Ffree tu free, KFret (Rval v 1) :: K)
      | KFclean tu , Rloc p free => Atau (Ffree tu free, KFret (Rloc p 1) :: K)
      | KFint2bool ty , Rval w free =>
          Apure (fun c' => exists b,
            m_int2bool σ ty w b /\ c' = (Fret (Rval (Vbool b) free), K))
      | KFptr2bool , Rval (Vptr p) free =>
          Atau (Fret (Rval (Vbool (bool_decide (p <> nullptr))) free), K)
      | KFintegral tu from to , Rval w free =>
          Apure (fun c' => exists v',
            m_integral σ tu from to w v' /\ c' = (Fret (Rval v' free), K))
      | KFfloat tu from to , Rval w free =>
          Apure (fun c' => exists v',
            m_float σ tu from to w v' /\ c' = (Fret (Rval v' free), K))
      | KFconst v , Rtemps free => Atau (Fret (Rval v free), K)
      | KFinit_store ty c p , Rval w free =>
          Astore ty c p w (Fret (Rtemps free), K)
      | KFret r , Rdone => Atau (Fret r, K)
      | KFthen f , Rdone => Atau (f, K)
      | KFexpr tu , Rtemps free =>
          Atau (Ffree tu free, KFret (Rstmt Normal) :: K)
      | KFif ty tu ρ thn els , Rval w free =>
          truth σ ty w (fun b =>
            (Ffree tu free, KFthen (Fexec tu ρ (if b then thn else els)) :: K))
      | KFseq tu ρ ss , Rstmt rt =>
          match rt with
          | Normal => Atau (Fblock tu ρ ss, K)
          | Goto _ => Aloop
          | _ => Atau (Fret (Rstmt rt), K)
          end
      | KFdecls tu ds acc , Renv ρ free =>
          Atau (Fdecls tu ρ ds (free >*> acc), K)
      | KFdecl tu ρ free , Rtemps frees =>
          Atau (Ffree tu frees, KFret (Renv ρ free) :: K)
      | KFdecl_block tu ss , Renv ρ free =>
          Atau (Fblock tu ρ ss, KFscope tu free :: K)
      | KFscope tu free , Rstmt rt =>
          match rt with
          | ReturnNRVO _ _ | Goto _ => Aloop
          | _ => Atau (Ffree tu free, KFret (Rstmt rt) :: K)
          end
      | KFloop tu ρ s , Rstmt rt =>
          match rt with
          | Break => Atau (Fret (Rstmt Normal), K)
          | Normal | Continue => Atau (Fexec tu ρ s, K)
          | _ => Atau (Fret (Rstmt rt), K)
          end
      | KFreturn tu p , Rtemps frees =>
          Atau (Ffree tu frees, KFret (Rstmt (ReturnVal p)) :: K)
      (* The test of a <<do>> loop gives [Continue] or [Break] to [KFloop]. *)
      | KFdo tu ρ test , Rstmt rt =>
          match rt with
          | Normal | Continue =>
              Atau (Feval VCo tu ρ test, KFif (type_of test) tu ρ Scontinue Sbreak :: K)
          | _ => Atau (Fret (Rstmt rt), K)
          end
      | KFfor tu ρ incr , Rstmt rt =>
          match rt with
          | Normal | Continue =>
              match incr with
              | Some e => Atau (Fdiscard tu ρ e, KFexpr tu :: K)
              | None => Atau (Fret (Rstmt Normal), K)
              end
          | _ => Atau (Fret (Rstmt rt), K)
          end
      | KFfor_decl tu test incr body , Renv ρ free =>
          Atau (Fexec tu ρ (for_body test body), KFfor tu ρ incr :: KFscope tu free :: K)
      | KFcall ret , Rstmt rt =>
          match rt with
          | ReturnVal p => Atau (Fret (Robj p), K)
          | Normal | ReturnVoid =>
              (* This follows [Kreturn]: the result of a function that
                 returns <<void>> is a new object of type <<void>>. *)
              match drop_qualifiers ret with
              | Tvoid =>
                  if q_const (take_qualifiers ret) then Aloop
                  else Aalloc Tvoid (fun p => (Fret (Rstmt (ReturnVal p)), KFcall ret :: K))
              | _ => Astuck
              end
          | _ => Astuck
          end
      (* A result of the wrong kind for the frame: no step. *)
      | _ , _ => Astuck
      end.

    (** *** Function calls

        This follows [wp_func] ([logic/func.v]). The body of the function
        runs in the translation unit of the program ([genv_tu σ]). *)

    (** This follows [bind_vars], without the variadic functions. *)
    Fixpoint bind_params (ts : list (ident * decltype)) (args : list ptr)
        (ρ : region) : option region :=
      match ts , args with
      | nil , nil => Some ρ
      | xty :: ts , p :: args => bind_params ts args (Rbind xty.1 p ρ)
      | _ , _ => None
      end.

    (** TODO: [bind_vars] makes the <<const>> parameters constant with
        [wp_make_const], and [Kcleanup] makes them mutable again. [wp_const]
        is a parameter of BRiCk without an elimination rule. Thus, the
        machine does not support the <<const>> parameters. *)
    Definition params_ok (ts : list (ident * decltype)) : bool :=
      forallb (fun xty : ident * decltype => negb (q_const (decompose_type xty.2).1)) ts.

    (** The configuration that enters the code [o] with the arguments [args].
        The machine supports only the functions with a body in C++. *)
    Definition enter_code (o : ObjValue) (args : list ptr) (K : list frame) : cfg :=
      match o with
      | Ofunction f =>
          match f.(f_body) , f.(f_arity) with
          | Some (Impl body) , Ar_Definite =>
              if params_ok f.(f_params) then
                match bind_params f.(f_params) args (Remp None None f.(f_return)) with
                | Some ρ => (Fexec (genv_tu σ) ρ body, KFcall f.(f_return) :: K)
                | None => (Floop, K)
                end
              else (Floop, K)
          | _ , _ => (Floop, K)
          end
      | _ => (Floop, K)
      end.

    (** The call of the code at [fp] through a pointer of type [ft]. The call
        has no step if there is no code at [fp], or if the code has a
        different type. *)
    Definition plan_call (ft : type) (fp : ptr) (args : list ptr) (K : list frame) : action :=
      Apure (fun c' => exists o,
        mem_code σ fp o /\ ft = type_of_value o /\ c' = enter_code o args K).

    Definition plan (c : cfg) : action :=
      let '(f, K) := c in
      match f with
      | Feval vc tu ρ e =>
          if static_ok vc e then
            match vc with
            | VCo => plan_operand tu ρ e K
            | VCl => plan_lval tu ρ e K
            | VCx => plan_xval tu ρ e K
            end
          else Aloop
      | Fdiscard tu ρ e => plan_discard tu ρ e K
      | Finitialize tu ρ qty p e => plan_initialize tu ρ qty p e K
      | Finit _ _ _ _ _ => Aloop
      | Fexec tu ρ s => plan_stmt tu ρ s K
      | Fblock tu ρ ss => plan_block tu ρ ss K
      | Fdecls tu ρ ds acc =>
          match ds with
          | nil => Atau (Fret (Renv ρ acc), K)
          | d :: ds => Atau (Fdecl tu ρ d, KFdecls tu ds acc :: K)
          end
      | Fdecl tu ρ d => plan_decl tu ρ d K
      | Ffree tu free => plan_free tu free K
      | Fapply2 o r1 r2 free => plan_apply2 o r1 r2 free K
      | Fcall ft fp args => plan_call ft fp args K
      | Fret r =>
          match K with
          | nil => Avalue
          | fr :: K => plan_ret r fr K
          end
      | Floop => Aloop
      end.

    (** ** The step relation *)

    Definition run (a : action) (c : cfg) (m : mem) (c' : cfg) (m' : mem) : Prop :=
      match a with
      | Atau c1 => c' = c1 /\ m' = m
      | Achoice c1 c2 => (c' = c1 \/ c' = c2) /\ m' = m
      | Apure P => P c' /\ m' = m
      | Amem P => P m c' /\ m' = m
      | Aload ty p k =>
          exists v, mem_load σ m ty p v /\ c' = k v /\ m' = m
      | Astore ty b p v c1 => mem_store σ m ty b p v m' /\ c' = c1
      | Aalloc ty k =>
          (exists p, mem_alloc σ m ty p m' /\ c' = k p) \/ (c' = c /\ m' = m)
      | Afree ty p c1 => mem_free σ m ty p m' /\ c' = c1
      | Aassume φ c1 => (φ /\ c' = c1 /\ m' = m) \/ (~ φ /\ c' = c /\ m' = m)
      | Aloop => c' = c /\ m' = m
      | Astuck => False
      | Avalue => False
      end.

    Definition mstep (c : cfg) (m : mem) (c' : cfg) (m' : mem) : Prop :=
      run (plan c) c m c' m'.

    (** ** The language *)

    Definition cfg_of_res (r : res) : cfg := (Fret r, nil).
    Definition cfg_to_res (c : cfg) : option res :=
      match c with
      | (Fret r, nil) => Some r
      | _ => None
      end.

    Definition cpp_prim_step (c : cfg) (m : mem) (κ : list Empty_set)
        (c' : cfg) (m' : mem) (efs : list cfg) : Prop :=
      κ = nil /\ efs = nil /\ mstep c m c' m'.

    Lemma cpp_lang_mixin : LanguageMixin cfg_of_res cfg_to_res cpp_prim_step.
    Proof.
      split.
      - done.
      - move=> [f K] r /=. destruct f => //. destruct K => //. by case=> ->.
      - move=> [f K] m κ c' m' efs [_ [_ H]] /=.
        destruct f => //. destruct K => //.
    Qed.

    Canonical Structure cpp_lang : language := Language cpp_lang_mixin.
  End plan.
End with_mem.

#[global] Arguments cpp_lang {_} _.

(** ** Determinism of the primitive operations

The rules of the logic give one result for each operator ("NOTE the following
axioms assume that [eval_binop] is deterministic", in [expr.v]). BRiCk gives
these operators as parameters with introduction rules only, thus their
determinism is an assumption about the instance of that interface. *)
Class MachineDet {MM : MachineMem} : Prop :=
{ m_truth_det : forall σ ty w b1 b2,
    m_truth σ ty w b1 -> m_truth σ ty w b2 -> b1 = b2
; m_unop_det : forall σ tu o t1 t w v1 v2,
    m_unop σ tu o t1 t w v1 -> m_unop σ tu o t1 t w v2 -> v1 = v2
; m_binop_det : forall σ m tu o t1 t2 t w1 w2 v1 v2,
    m_binop σ m tu o t1 t2 t w1 w2 v1 -> m_binop σ m tu o t1 t2 t w1 w2 v2 -> v1 = v2
; m_int2bool_det : forall σ ty w b1 b2,
    m_int2bool σ ty w b1 -> m_int2bool σ ty w b2 -> b1 = b2
; m_integral_det : forall σ tu from to w v1 v2,
    m_integral σ tu from to w v1 -> m_integral σ tu from to w v2 -> v1 = v2
; mem_code_det : forall σ p o1 o2,
    mem_code σ p o1 -> mem_code σ p o2 -> o1 = o2
; m_float_det : forall σ tu from to w v1 v2,
    m_float σ tu from to w v1 -> m_float σ tu from to w v2 -> v1 = v2 }.

(** ** Monotonicity of the primitive operations

The frame rules of the logic ([wp_operand_frame] and the others) let a proof
for the translation unit [tu1] apply to a larger unit [tu2]
([sub_module tu1 tu2]). Thus, each premise of a rule that mentions the
translation unit must be monotone. BRiCk does not give this property for the
operators that are parameters. *)
Class OperatorMono : Prop :=
{ eval_unop_mono : forall (σ : genv) tu tu' o t1 t v v',
    sub_module tu tu' -> eval_unop (σ:=σ) tu o t1 t v v' -> eval_unop (σ:=σ) tu' o t1 t v v'
; eval_binop_pure_mono : forall (σ : genv) tu tu' o t1 t2 t v1 v2 v',
    sub_module tu tu' ->
    eval_binop_pure (σ:=σ) tu o t1 t2 t v1 v2 v' ->
    eval_binop_pure (σ:=σ) tu' o t1 t2 t v1 v2 v'
; conv_int_mono : forall (σ : genv) tu tu' from to v v',
    sub_module tu tu' -> tu' ⊧ σ ->
    conv_int (σ:=σ) tu from to v v' -> conv_int (σ:=σ) tu' from to v v'
; enum_conv_ok_mono : forall (σ : genv) tu tu' from to v,
    sub_module tu tu' -> tu' ⊧ σ ->
    enum_conv_ok (σ:=σ) tu from to v -> enum_conv_ok (σ:=σ) tu' from to v }.
