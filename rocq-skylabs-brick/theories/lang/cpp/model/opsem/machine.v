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
Require Import skylabs.lang.cpp.logic.dispatch.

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
- [mem_ref σ m ty p]: [p] is a valid reference to an object of type [ty] in
  [m]. The computation of the address of a member or of an array element
  needs it: in C++, an invalid address is undefined behavior even without an
  access.
- [mem_alloc_array σ m ty n p m']: [m'] is [m] with a new array of [n]
  uninitialized elements of the scalar type [ty] at [p]. The machine keeps
  the elements: the program does not own them yet.
- [mem_claim_array σ m ty n p m']: [m'] is [m] after the machine gives the
  uninitialized elements of the array at [p], which it keeps, to the
  program. The initialization of a local array starts with this step.
- [mem_derivation σ m p cls path]: the object of class [cls] at [p] is a
  subobject, along the path [path] (not empty), of an object of the class
  [head path]: the most-derived class, or the class whose constructor or
  destructor runs ([derivationR], [class.cdtor]). This is the dynamic type
  for a virtual call. No derivation for [p] means no step.
- [mem_alloc_obj σ m ty p m']: [m'] is [m] with new storage for an object of
  the class type [ty] at [p]. The machine keeps the storage
  ([tblockR ty]): the program does not own it yet.
- [mem_claim_obj σ m ty p m']: [m'] is [m] after the machine gives the
  storage at [p], which it keeps, to the program. A constructor call for a
  local variable starts with this step.
- [mem_free_obj σ m ty p m']: [m'] is [m] without the storage of the object
  of class type [ty] at [p].
- [mem_open_struct σ m cls p m']: [m'] is [m] after the start of the
  construction of the object of class [cls] at [p]: the storage becomes the
  uninitialized fields and the padding of the object.
- [mem_close_struct σ m cls p m']: the inverse of [mem_open_struct], at the
  end of a destructor.
- [mem_identity σ m op cls p m']: [m'] is [m] after the identity change
  [op] of the object of class [cls] at [p]: the machine writes the dynamic
  type ([mem_derivation]) of the object and of its base subobjects. [IOinit]
  ([wp_init_identity], at the end of the initialization of the bases of a
  constructor) and [IOsettle] ([wp_settle_identity], before the destructor
  of a base) set the paths; [IOrevert] ([wp_revert_identity], after the
  destruction of the fields in a destructor) is the inverse of [IOinit].
- [mem_type_info σ m ty t p]: the <<std::type_info>> object for the type
  [ty] ([type_infoR]) is at [p], and [t] is its type (the type of the
  <<typeid>> expression). These objects have static storage duration
  ([expr.typeid]/1). The machine loops if it has no such object.
- [mem_bf_load σ m p cls run f z]: the bit-field [f] of the run [run]
  ([bitfieldsR]) of the object of class [cls] at [p] holds [z].
- [mem_bf_store σ m p cls run f z m']: [m'] is [m] after the store of [z] to
  that bit-field.
- [mem_new_obj σ m ty ps pobj m']: [m'] is [m] after a new-expression
  creates an uninitialized object of type [ty] at [pobj] in the storage at
  [ps] that the allocation function gave ([wp_operand_new]). The memory
  records the new object, its type and its storage ([new_token]).
*)

(** An identity change of an object ([mem_identity]). *)
Variant ident_op : Set := IOinit | IOrevert | IOsettle.

Class MachineMem : Type :=
{ mem : Type
; mem_load : genv -> mem -> Rtype -> ptr -> val -> Prop
; mem_store : genv -> mem -> Rtype -> bool -> ptr -> val -> mem -> Prop
; mem_alloc : genv -> mem -> Rtype -> ptr -> mem -> Prop
; mem_free : genv -> mem -> Rtype -> ptr -> mem -> Prop
; mem_retag : genv -> mem -> Rtype -> bool -> bool -> ptr -> mem -> Prop
; mem_binop : genv -> mem -> translation_unit -> BinOp ->
    type -> type -> type -> val -> val -> val -> Prop
; mem_code : genv -> ptr -> ObjValue -> Prop
; mem_ref : genv -> mem -> type -> ptr -> Prop
; mem_alloc_array : genv -> mem -> Rtype -> N -> ptr -> mem -> Prop
; mem_claim_array : genv -> mem -> Rtype -> N -> ptr -> mem -> Prop
; mem_derivation : genv -> mem -> ptr -> globname -> list globname -> Prop
; mem_alloc_obj : genv -> mem -> Rtype -> ptr -> mem -> Prop
; mem_claim_obj : genv -> mem -> Rtype -> ptr -> mem -> Prop
; mem_free_obj : genv -> mem -> Rtype -> ptr -> mem -> Prop
; mem_open_struct : genv -> mem -> globname -> ptr -> mem -> Prop
; mem_close_struct : genv -> mem -> globname -> ptr -> mem -> Prop
; mem_identity : genv -> mem -> ident_op -> globname -> ptr -> mem -> Prop
; mem_type_info : genv -> mem -> type -> type -> ptr -> Prop
; mem_bf_load : genv -> mem -> ptr -> globname -> ident -> ident -> Z -> Prop
; mem_bf_store : genv -> mem -> ptr -> globname -> ident -> ident -> Z -> mem -> Prop
; mem_new_obj : genv -> mem -> type -> ptr -> ptr -> mem -> Prop }.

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
| Rbf (p : ptr) (od : option bf_designator) (free : FreeTemps.t)
  (* ^^ the result of a glvalue that can be a bit-field
     ([wp_bitfield_glval]): the bit-field [d] of the object at [p] if [od]
     is [Some d], else the object at [p]; and its temporaries *)
| Rdone.
  (* ^^ the end of a destruction *)

(** The operation on the results of two operands. *)
Variant op2 : Type :=
| Obinop (tu : translation_unit) (o : BinOp) (t1 t2 t : type)
| Oassign (ty : type)
| Oassign_op (tu : translation_unit) (o : BinOp) (sty from tl tr resT to : type)
  (* ^^ a compound assignment: the object has the type [sty]. The value of
     the object converts from [from] to [tl], the operation gives a value of
     type [resT], and that value converts to [to]. *)
| Oassign_ptr (tu : translation_unit) (o : BinOp) (sty t1 t2 : type)
  (* ^^ a compound assignment to a pointer object of type [sty]: the operation
     has the types [t1], [t2] and the result type [t1] *)
| Osubscript (side : bool) (ity t : type)
  (* ^^ an array subscript with elements of type [t] and an index of type
     [ity]. [side]: the left result is the base, else the index. *)
| Obf_assign (ty : type).
  (* ^^ an assignment to a glvalue that can be a bit-field ([Ebf_assign]) *)

(** An item of the evaluation of a function call ([wp_args]): the function
    operand, or an argument with the type of its parameter. *)
Variant call_item : Type :=
| CIfun (e : Expr)
| CIarg (ty : type) (e : Expr)
| CIobj (arrow : bool) (e : Expr).
  (* ^^ the object of a member call ([read_arrow]) *)

(** The data for the end of a function call: the mode of the call, the type
    of the function, the type of the call expression, and the parameter
    types. *)
Variant call_fin : Type :=
| CallFin (vc : vcat) (fty : type) (rty : type) (ts : list type)
| CallMFin (vc : vcat) (fty : type) (fp : ptr) (rty : type) (ts : list type)
  (* ^^ a member call of the code at [fp]: the first item is the object *)
| CallGFin (vc : vcat) (fty : type) (fp : ptr) (rty : type) (ts : list type)
  (* ^^ a call of the code at [fp]: each item is an argument *)
| CallVFin (vc : vcat) (tq : type_qualifiers) (cls : globname) (fn : obj_name)
    (fty : type) (rty : type) (ts : list type)
  (* ^^ a virtual member call of [fn] ([dispatch Virtual]) on an object of
     the static class [cls] with the qualifiers [tq]: the first item is the
     object *)
| CallSFin (vc : vcat) (fty : type) (fp : ptr) (rty : type) (ts : list type)
  (* ^^ a static member function called through an object ([dispatch
     Static]): the first item is the object, which the call does not get *)
| CallCFin (fty : type) (fp : ptr) (this : ptr) (ts : list type)
  (* ^^ a constructor call ([wp_init_constructor]) of the code at [fp] for
     the object at [this]: each item is an argument *)
| CallIFin (fty : type) (p : ptr) (ts : list type)
  (* ^^ a call that initializes the object at [p] ([wp_init_call]): the
     first item is the function, the other items are arguments. The result
     object of the call is at [p] ([ret_slot]). *)
| CallMIFin (fty : type) (fp : ptr) (p : ptr) (ts : list type)
| CallVIFin (tq : type_qualifiers) (cls : globname) (fn : obj_name) (fty : type)
    (p : ptr) (ts : list type)
| CallSIFin (fty : type) (fp : ptr) (p : ptr) (ts : list type)
| CallGIFin (fty : type) (fp : ptr) (p : ptr) (ts : list type).
  (* ^^ [CallMFin], [CallVFin], [CallSFin] and [CallGFin] for a call that
     initializes the object at [p] ([wp_init_member_call],
     [wp_init_operator_call]): the end of the call is [KFinit_ret] *)

(** The finished items of a function call, the last one first: the position
    of the item in the result list ([nd_seqs']), its pointer, and its
    temporaries. *)
Notation call_acc := (list (nat * ptr * FreeTemps.t)).

(** The kind of a field of a supported class ([struct_fields]): a scalar
    field with its stored type ([scalar_type]), or a field of the class type
    [Tnamed cls] without qualifiers. *)
Variant fld_kind : Type :=
| FKscalar (ty : type)
| FKclass (cls : globname).

(** An item of the initialization of a class object by a constructor
    ([wp_struct_initializer_list]): a base class [b] with its initializer
    ([wpi_bases]), or a field with its type, its name and its initializer,
    if any ([wpi_members]). *)
Variant init_item : Type :=
| IIbase (b : globname) (e : Expr)
| IIident
  (* ^^ the identity of the object after its bases ([wp_init_identity]) *)
| IIfield (ty : type) (f : field_name.t) (oe : option Expr).

(** An item of the end of the lifetime of a class object, after the body of
    its destructor ([wp_dtor]): the destruction of the subobject at the
    offset [o] of the kind [k] (a field or a base), the identity change
    after the fields ([wp_revert_identity]), and the identity change before
    the destructor of the base [b] ([wp_settle_identity]). *)
Variant dtor_item : Type :=
| DIsub (o : offset) (k : fld_kind)
| DIrevert
| DIsettle (b : globname).

Inductive focus : Type :=
| Feval (vc : vcat) (tu : translation_unit) (ρ : region) (e : Expr)
| Fdiscard (tu : translation_unit) (ρ : region) (e : Expr)
| Finitialize (tu : translation_unit) (ρ : region) (qty : type) (p : ptr) (e : Expr)
| Finit (tu : translation_unit) (ρ : region) (ty : type) (p : ptr) (e : Expr)
  (* ^^ the initialization of an aggregate or of a class object ([wp_init]).
     The machine supports only arrays of scalars ([plan_init]). *)
| Finitlist (tu : translation_unit) (ρ : region) (ety : type) (p : ptr)
    (es : list Expr) (idx : Z) (free : FreeTemps.t)
  (* ^^ the initialization of the elements [idx], [idx + 1], ... of the array
     at [p] with [es] ([wp_array_init]); [free] are the temporaries so far *)
| Ffill (ty : type) (c : bool) (p : ptr) (v : val) (ixs : list N)
  (* ^^ the store of [v] to the elements [ixs] of the array at [p] *)
| Fclaim (ty : type) (n : N) (p : ptr) (f : focus)
  (* ^^ the machine gives the elements of the array at [p] to the program
     ([Aclaim_array]), then [f] *)
| Fexec (tu : translation_unit) (ρ : region) (s : Stmt)
| Fblock (tu : translation_unit) (ρ : region) (ss : list Stmt)
| Fdecls (tu : translation_unit) (ρ : region) (ds : list VarDecl) (acc : FreeTemps.t)
| Fdecl (tu : translation_unit) (ρ : region) (d : VarDecl)
| Ffree (tu : translation_unit) (free : FreeTemps.t)
| Fapply2 (o : op2) (r1 r2 : res) (free : FreeTemps.t)
| Fcall (ft : type) (fp : ptr) (args : list ptr)
| Fvcall (tq : type_qualifiers) (cls : globname) (fn : obj_name) (fty : type)
    (this : ptr) (args : list ptr)
  (* ^^ a virtual call of [fn] on the object at [this] of the static class
     [cls] ([resolve_virtual]): the dispatch, then the call *)
| Fconst (from to : cQp.t) (p : ptr) (ty : decltype)
| Fbind (ts : list (ident * decltype)) (args : list ptr) (ρ : region)
    (consts : list (ptr * decltype)) (body : Stmt) (ret : type)
  (* ^^ the binding of the parameters of a function ([bind_vars]) *)
| Fmutables (consts : list (ptr * decltype))
  (* ^^ [wp_make_mutables], for the list in the reverse order *)
| Farg (tu : translation_unit) (ρ : region) (it : call_item)
  (* ^^ the evaluation of one item of a function call *)
| Fargs (eo : evaluation_order.t) (tu : translation_unit) (ρ : region)
    (pending : list call_item) (acc : call_acc) (fin : call_fin)
  (* ^^ the evaluation of the items of a function call, then the call *)
| Finitref (tu : translation_unit) (ρ : region) (t : type) (rv : bool) (p : ptr) (e : Expr)
  (* ^^ the initialization of the reference of type [Tref t] ([rv = false])
     or [Trv_ref t] ([rv = true]) at [p] with [e] ([wp_initialize]) *)
| Fopen (cls : globname) (p : ptr) (f : focus)
  (* ^^ the start of the construction of the object of class [cls] at [p]
     ([Aopen_struct]), then [f] *)
| Fcbind (ts : list (ident * decltype)) (args : list ptr) (ρ : region)
    (consts : list (ptr * decltype)) (cls : globname) (p : ptr)
    (items : list init_item) (body : Stmt)
  (* ^^ the binding of the parameters of a constructor ([bind_vars]), then
     the initialization of the members [items] ([Finits]), then the body *)
| Finits (tu : translation_unit) (ρ : region) (cls : globname) (p : ptr)
    (items : list init_item)
  (* ^^ the initialization of the members [items] of the object of class
     [cls] at [p] ([wpi_members]). [None]: the default initialization of a
     scalar member, which has no effect. *)
| Feach (tu : translation_unit) (ρ : region) (items : list (ptr * type * Expr))
    (free : FreeTemps.t)
  (* ^^ the initialization of the objects [items] in order ([wp_each]); the
     temporaries [free] stay until the end of the full expression *)
| Fdmembers (cls : globname) (p : ptr) (flds : list dtor_item)
  (* ^^ the items [flds] of the end of the object of class [cls] at [p]: the
     fields, the last field first ([wpd_members]), the identity change
     ([wp_revert_identity]), then the bases, the last base first
     ([wpd_bases]); then the end of the object ([Aclose_struct]) *)
| Ficall (tu : translation_unit) (ρ : region) (p : ptr) (e : Expr)
  (* ^^ the member call or the operator call [e] that initializes the object
     at [p] ([plan_imcall]) *)
| Fret (r : res)
| Fatom_args (tu : translation_unit) (ρ : region) (ao : AtomicOp) (ty : type)
    (pending : list Expr) (acc : list (nat * val * FreeTemps.t))
  (* ^^ the evaluation of the arguments of an atomic operation in the order
     [nd] ([wp_operand_atomic]): the finished arguments are in [acc], as for
     [Fargs]; then [Fatom] *)
| Fatom (ao : AtomicOp) (ty : type) (ws : list val) (free : FreeTemps.t)
  (* ^^ the atomic operation [ao] with the access type [ty] on the argument
     values [ws] ([wp_atom]); [free] are the temporaries of the arguments *)
| Fbf (tu : translation_unit) (ρ : region) (e : Expr)
  (* ^^ the evaluation of a glvalue that can be a bit-field
     ([wp_bitfield_glval]); the result is [Rbf] *)
| Ftypeinfo (ty t : type) (free : FreeTemps.t)
  (* ^^ the location of the <<std::type_info>> object of type [t] for the
     type [ty] ([mem_type_info]), with the temporaries [free] *)
| Floop
| Fstuck.

Inductive frame : Type :=
(* expressions *)
| KFl2r (ty : type)
(* bit-fields: the frames take an [Rbf] result *)
| KFbf_field (ot : option type) (d : bf_designator)
  (* ^^ after the object of [Ebitfield]: the bit-field [d] of the object.
     If [ot] is [Some t], the object is a pointer to an object of type [t]. *)
| KFbf_glvalue
  (* ^^ an ordinary location ([Rloc]) becomes an [Rbf] without a bit-field *)
| KFbf_comma (tu : translation_unit) (ρ : region) (e2 : Expr)
| KFbf_cond (ty : type) (tu : translation_unit) (ρ : region) (th el : Expr)
| KFbf_l2r (ty : type)
  (* ^^ the load of the value of a glvalue of erased type [ty] that can be
     a bit-field *)
| KFbf_store (p : ptr) (d : bf_designator) (r : res)
  (* ^^ the store of the value that the expression gives, reduced to the
     width of the bit-field [d] of the object at [p], then the result [r] *)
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
| KFderef (ty : type)
| KFcond (vc : vcat) (ty : type) (tu : translation_unit) (ρ : region) (th el : Expr)
(** [Eif2]: the common operand is in the temporary [p]. The frame evaluates
    the test in the region [ρ] that binds [p]. *)
| KFcond2 (vc : vcat) (tu : translation_unit) (ρ : region) (tst th el : Expr)
    (ty : type) (p : ptr)
(** [Eif2]: the frame selects a branch. [free1] destroys the temporary. *)
| KFcond2_br (vc : vcat) (tty : type) (tu : translation_unit) (ρ : region)
    (th el : Expr) (ty : type) (p : ptr) (free1 : FreeTemps.t)
| KFclean (tu : translation_unit)
| KFinit_clean (tu : translation_unit)
  (* ^^ after the initialization of [Eandclean e] ([wp_init_clean]): the
     destruction of the temporaries *)
| KFint2bool (ty : type)
| KFptr2bool
| KFintegral (tu : translation_unit) (from to : type)
| KFfloat (tu : translation_unit) (from to : type)
| KFconst (v : val)
| KFoffset (off : offset)
  (* ^^ a pointer to a base or a derived class; the null pointer stays null *)
| KFoffset_loc (ty : type) (off : offset)
  (* ^^ a glvalue of a base or a derived class: the location moves by [off],
     and must be a valid reference of type [ty] ([mem_ref]) *)
| KFdyncast (src : globname) (target : option globname)
  (* ^^ the <<dynamic_cast>> of a pointer to an object of the static class
     [src] to a pointer to [target] ([Some target]) or to <<void>> ([None]):
     the machine reads the dynamic type ([mem_derivation], [dyncast_res]) *)
| KFdyncast_loc (src target : globname)
  (* ^^ the <<dynamic_cast>> of a glvalue of the static class [src] to a
     reference to [target] ([dyncast]) *)
| KFtypeid (cls : globname) (t : type)
  (* ^^ <<typeid>> of a glvalue of the polymorphic class [cls]: the machine
     reads the dynamic type ([mem_derivation]), then [Ftypeinfo] for the
     most-derived class *)
| KFinit_store (ty : type) (c : bool) (p : ptr)
| KFinit_ref (ty : type) (p : ptr)
  (* ^^ the binding of the reference at [p] to the location that the
     expression gives; [ty] is the erased type of the referenced object *)
| KFtemp (ty : type) (p : ptr)
  (* ^^ after the initialization of the temporary object of type [ty] at [p]
     ([Ematerialize_temp]): its location *)
| KFinitlist (tu : translation_unit) (ρ : region) (ety : type) (p : ptr)
    (es : list Expr) (idx : Z) (free : FreeTemps.t)
  (* ^^ after the initialization of the element [idx]: the other elements *)
| KFincdec (tu : translation_unit) (o : BinOp) (sty t ity : type) (pre : bool)
  (* ^^ an increment or a decrement of the object of type [sty] at the
     location that the expression gives. [pre]: the result is the location,
     else the old value. *)
| KFarith (tu : translation_unit) (o : BinOp) (from tl tr resT to : type) (w2 : val)
  (* ^^ the computation of a compound assignment or of an increment
     ([m_arith]) on the value that the expression gives *)
| KFstore (ty : type) (p : ptr) (r : res)
  (* ^^ the store of the value that the expression gives, then the result [r] *)
| KFincdec_ptr (tu : translation_unit) (o : BinOp) (sty : type) (pre : bool)
  (* ^^ an increment or a decrement of the pointer object of type [sty] *)
| KFbinop1 (tu : translation_unit) (o : BinOp) (t1 t2 t : type) (w2 : val)
  (* ^^ the operation [o] on the value that the expression gives and [w2] *)
| KFmember (nm : name) (m : atomic_name) (ty : type)
  (* ^^ the member [m] of type [ty] of the object of class [nm] at the
     location that the expression gives ([read_decl]) *)
| KFignore (ot : option type) (vc : vcat) (tu : translation_unit) (ρ : region) (e : Expr)
  (* ^^ after the object of [Emember_ignore]: the expression [e]. If [ot] is
     [Some t], the object is a pointer to an object of type [t]. *)
| KFinit_comma (tu : translation_unit) (ρ : region) (ty : type) (p : ptr) (e2 : Expr)
  (* ^^ after the discarded operand of [Ecomma] ([wp_init_comma]): the
     initialization of the object of type [ty] at [p] with [e2] *)
| KFinit_cond (tty : type) (tu : translation_unit) (ρ : region) (ty : type) (p : ptr)
    (th el : Expr)
  (* ^^ after the test of type [tty] of [Eif] ([wp_init_condition]): the
     initialization of the object of type [ty] at [p] with a branch *)
| KFinit_addfree (free1 : FreeTemps.t)
| KFatom_arg (tu : translation_unit) (ρ : region) (ao : AtomicOp) (ty : type)
    (pending : list Expr) (acc : list (nat * val * FreeTemps.t)) (pos : nat)
  (* ^^ after the argument at the position [pos] of an atomic operation: the
     other arguments *)
  (* ^^ after an initialization: the temporaries [free1] are added *)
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
| KFswitch (ty : type) (tu : translation_unit) (ρ : region)
    (cases : list ((Z -> Prop) * list Stmt))
  (* ^^ after the operand of type [ty] of a <<switch>>: the destruction of
     the temporaries, then the selection of an entry of [cases] *)
| KFswitch_sel (ty : type) (tu : translation_unit) (ρ : region)
    (cases : list ((Z -> Prop) * list Stmt)) (w : val)
  (* ^^ after the destruction of the temporaries: the selection of an entry
     of [cases] for the value [w] *)
| KFswitch_body
  (* ^^ after the body of a <<switch>>: [Break] becomes [Normal] ([Kswitch]) *)
(* functions *)
| KFcall (ret : type) (consts : list (ptr * decltype))
  (* ^^ after the body of a function: the <<const>> parameters [consts]
     become mutable again *)
| KFcallee (ret : type) (rt : ReturnType)
  (* ^^ after that: the result of the function *)
| KFbind (ts : list (ident * decltype)) (args : list ptr) (ρ : region)
    (consts : list (ptr * decltype)) (body : Stmt) (ret : type)
  (* ^^ after one <<const>> parameter became constant: the other parameters *)
| KFmutables (consts : list (ptr * decltype))
(* function calls: the caller side *)
| KFfunptr
  (* ^^ after the function operand: its pointer *)
| KFargobj (p : ptr)
| KFargcls (ty : type) (p : ptr)
  (* ^^ after the initialization of the argument object [p] of class type
     [ty]: its destruction is a temporary ([wp_arg]) *)
  (* ^^ after the initialization of the argument object [p] *)
| KFargs (eo : evaluation_order.t) (tu : translation_unit) (ρ : region)
    (pending : list call_item) (acc : call_acc) (pos : nat) (fin : call_fin)
  (* ^^ after one item at the position [pos]: the other items *)
| KFcall_ret (tu : translation_unit) (vc : vcat) (rty : type) (ifree free : FreeTemps.t)
  (* ^^ after the call: the immediate destructions, then the receive step *)
| KFinit_ret (tu : translation_unit) (p : ptr) (ifree free : FreeTemps.t)
  (* ^^ after a call that initializes the object at [p] ([init_receive]):
     the result object must be at [p]; then the immediate destructions. The
     callee finds [p] on the stack ([ret_slot]). *)
| KFrecv (vc : vcat) (rty : type) (free : FreeTemps.t)
  (* ^^ the receive step ([operand_receive], [lval_receive], [xval_receive]) *)
| KFfree_ret (ty : type) (p : ptr) (r : res)
  (* ^^ the deallocation of the result object [p], then the result [r] *)
| KFthis (ty : type)
  (* ^^ after the object of a member call: the pointer to the object must be
     a valid reference to an object of type [ty] *)
(* constructors and destructors *)
| KFcbind (ts : list (ident * decltype)) (args : list ptr) (ρ : region)
    (consts : list (ptr * decltype)) (cls : globname) (p : ptr)
    (items : list init_item) (body : Stmt)
  (* ^^ after one <<const>> parameter of a constructor became constant *)
| KFinits (tu : translation_unit) (ρ : region) (cls : globname) (p : ptr)
    (items : list init_item)
  (* ^^ after the initialization of one member: the destruction of the
     temporaries, then the other members *)
| KFeach (tu : translation_unit) (ρ : region) (items : list (ptr * type * Expr))
    (free : FreeTemps.t)
  (* ^^ after the initialization of one object of [Feach]: the other objects *)
| KFdtor (cls : globname) (p : ptr)
  (* ^^ after the body of the destructor of the object of class [cls] at
     [p]: the destruction of the fields ([Fdmembers]), the end of the
     object ([Aclose_struct]), then the result *)
| KFdtor_ret (ty : type) (p : ptr)
  (* ^^ after the call of the destructor of the object of type [ty] at [p]
     ([wp_destructor]): the deallocation of the storage and of the result *)
(* new-expressions and delete-expressions *)
| KFnew (tu : translation_unit) (ρ : region) (aty : type) (oinit : option Expr)
  (* ^^ after the call of the allocation function: the creation of the
     object of type [aty] in the storage ([Anew]), then its initialization *)
| KFnew_ret (pobj : ptr) (free : FreeTemps.t)
  (* ^^ after the initialization of the new object at [pobj]: the result
     is [pobj]; the temporaries of the initialization come before [free] *)
| KFdmember (cls : globname) (p : ptr) (flds : list dtor_item).
  (* ^^ after the call of the destructor of a class field or of a base
     ([wpd_members], [wpd_bases]): the deallocation of the result, then the
     other subobjects [flds]. The storage of the subobject stays: the
     program gives it back as [tblockR] ([wp_destructor]), and
     [Aclose_struct] takes it. *)

Definition cfg : Type := focus * list frame.

(** ** Actions *)

Section with_mem.
  Context {MM : MachineMem}.

  (** The atomic operations that the machine supports.
      [AOfetch post sz sgn f p n] is the operation [f] with the argument [n]
      on the object at [p]. Its result is the new value if [post], else the
      old value. *)
  Variant atom_op : Type :=
  | AOload (p : ptr)
  | AOstore (p : ptr) (v : val)
  | AOxchg (p : ptr) (v : val)
  | AOfetch (post : bool) (sz : int_rank) (sgn : signed) (f : Z -> Z -> Z) (p : ptr) (n : Z).

  (**
  The next action of a configuration.

  - [Atau c]: a silent step to [c].
  - [Achoice c1 c2]: a silent step to [c1] or to [c2].
  - [Apure P]: a silent step to each [c] such that [P c].
  - [Amem P]: a silent step to each [c] such that [P m c], where [m] is the
    memory.
  - [Aload ty p k]: a step to [k v], where [v] is the value of the scalar of
    type [ty] at [p].
    The lvalue-to-rvalue conversion ([KFl2r]) has no step after the load
    of an indeterminate value ([init_checked]).
  - [Astore ty c p v c']: the store of [v], then [c'].
  - [Aalloc ty k]: the allocation of an object of type [ty] at some [p], then
    [k p]. The allocation can also fail; then the machine loops.
  - [Afree ty p c']: the deallocation of the object, then [c'].
  - [Aretag ty b b' p c']: the change of the constness of the scalar object
    of type [ty] at [p] from [b] to [b'], then [c'].
  - [Aalloc_array ty n k]: the allocation of an array of [n] elements of the
    scalar type [ty] at some [p], then [k p]. The machine keeps the
    uninitialized elements. The allocation can also fail; then the machine
    loops.
  - [Aclaim_array ty n p c']: the machine gives the elements of the array at
    [p], which it keeps, to the program, then [c']. If the machine does not
    keep such an array (for example, the storage does not come from
    [Aalloc_array]), the machine loops: it does not support that case.
  - [Aalloc_obj ty k]: the allocation of storage for an object of the class
    type [ty] at some [p], then [k p]. The machine keeps the storage. The
    allocation can also fail; then the machine loops.
  - [Aclaim_obj ty p c']: the machine gives the storage at [p], which it
    keeps, to the program, then [c']. If the machine does not keep such
    storage, the machine loops.
  - [Acheck_obj ty p c']: a step to [c'] if the machine keeps storage for
    an object of the class type [ty] at [p] (as [Aclaim_obj], but the
    machine continues to keep the storage). Else the machine loops.
  - [Afree_obj ty p c']: the deallocation of the storage of the object of
    class type [ty] at [p], then [c'].
  - [Aopen_struct cls p c']: the storage at [p] becomes the uninitialized
    scalar fields and the padding of an object of class [cls], then [c'].
    The storage of each class field becomes a kept block (as for
    [Aalloc_obj]).
  - [Aclose_struct cls p c']: the fields (the scalar fields and the storage
    of the class fields) and the padding of the object of class [cls] at
    [p] become storage again, then [c'].
  - [Aident op cls p c']: the identity change [op] ([mem_identity]) of the
    object of class [cls] at [p], then [c']. If the memory has no such
    change: for [IOinit] the machine loops; for [IOrevert] and [IOsettle]
    there is no step (for example, a second destructor call on a dead
    object).
  - [Aatom ty op k]: the atomic operation [op] with the access type [ty]
    in one step ([atom_step]), then [k w] for its result [w].
  - [Anew ty ps k]: a new-expression creates an uninitialized object of type
    [ty] at some [pobj] in the storage at [ps] ([mem_new_obj]), then
    [k pobj]. If the memory has no such step, the machine loops.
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
  | Aretag (ty : type) (b b' : bool) (p : ptr) (c' : cfg)
  | Aalloc_array (ty : type) (n : N) (k : ptr -> cfg)
  | Aclaim_array (ty : type) (n : N) (p : ptr) (c' : cfg)
  | Aalloc_obj (ty : type) (k : ptr -> cfg)
  | Aclaim_obj (ty : type) (p : ptr) (c' : cfg)
  | Acheck_obj (ty : type) (p : ptr) (c' : cfg)
  | Afree_obj (ty : type) (p : ptr) (c' : cfg)
  | Aopen_struct (cls : globname) (p : ptr) (c' : cfg)
  | Aclose_struct (cls : globname) (p : ptr) (c' : cfg)
  | Aident (op : ident_op) (cls : globname) (p : ptr) (c' : cfg)
  | Aatom (ty : type) (op : atom_op) (k : val -> cfg)
  | Abf_store (p : ptr) (cls : globname) (run f : ident) (z : Z) (c' : cfg)
  | Anew (ty : type) (ps : ptr) (k : ptr -> cfg)
  | Aassume (φ : Prop) (c : cfg)
  | Aloop
  | Astuck
  | Avalue.

  (** The temporaries of a result. *)
  Definition res_free (r : res) : FreeTemps.t :=
    match r with
    | Rval _ free | Rloc _ free | Rtemps free | Renv _ free | Rbf _ _ free => free
    | _ => 1
    end.

  (** The two types are equal up to qualifiers. *)
  Definition ty_eq (t1 t2 : type) : bool :=
    bool_decide (erase_qualifiers t1 = erase_qualifiers t2).

  (** The type is a pointer type, up to qualifiers. *)
  Definition is_ptr_type (t : type) : bool :=
    if drop_qualifiers t is Tptr _ then true else false.

  (** [tp] is the type of the pointer that the array of type [ta] decays to.
      Realigned array types are not supported. *)
  Definition array_decay_ok (tp ta : type) : bool :=
    match drop_qualifiers tp , drop_qualifiers ta with
    | Tptr ety , (Tarray ety' _ | Tincomplete_array ety' | Tvariable_array ety' _) =>
        ty_eq ety ety'
    | _ , _ => false
    end.

  (** The type is a floating-point type, up to qualifiers. *)
  Definition is_float_type (t : type) : bool :=
    if drop_qualifiers t is Tfloat_ _ then true else false.

  (** The types of the pseudo destructors that the machine supports: the
      types of the axioms [implicit_destruct_*] ([logic/layout.v]). The
      destruction of such an object has no effect on the memory. *)
  Definition pseudo_dtor_type (t : type) : bool :=
    match t with
    | Tnum _ _ | Tbool | Tnullptr | Tptr _ | Tmember_pointer _ _ => true
    | _ => false
    end.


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
    | VCo , Ebinop _ _ _ ty =>
        ty_eq (type_of e) ty && (nonptr_prim_type ty || is_ptr_type ty)
    | VCo , Ecast Cl2r e' | VCo , Ecast Cl2r_bitfield e' => ty_eq (type_of e) (type_of e')
    | VCo , Ecast Cint2bool _ | VCo , Ecast Cptr2bool _
    | VCo , Ecast Cfloat2bool _ => ty_eq (type_of e) Tbool
    | VCo , Ecast (Cintegral t) _ | VCo , Ecast (Cfloat2int t) _ =>
        ty_eq (type_of e) t && nonptr_prim_type t
    | VCo , Ecast (Cint2float t) _ | VCo , Ecast (Cfloat t) _ =>
        ty_eq (type_of e) t && is_float_type t
    | VCo , Ecast (Cnull2ptr t) _ | VCo , Ecast (Cnull2memberptr t) _ => ty_eq (type_of e) t
    | VCo , Ecast C2void _ => ty_eq (type_of e) Tvoid
    | VCo , Ecast (Cbitcast t) e' =>
        (* Bit casts in C++ convert between pointer types. *)
        ty_eq (type_of e) t && is_ptr_type t && is_ptr_type (type_of e')
    | VCo , Eimplicit_init t => ty_eq (type_of e) t
    | VCo , Ecast Cfun2ptr e' => ty_eq (type_of e) (Tptr (type_of e'))
    | VCo , Ecast (Cbuiltin2fun t) _ => ty_eq (type_of e) t
    | VCo , Ecast (Cderived2base _ t) _ | VCo , Ecast (Cbase2derived _ t) _ =>
        ty_eq (type_of e) t
    | VCo , Ecast Carray2ptr e' => array_decay_ok (type_of e) (type_of e')
    | VCo , Ecast Cuser e' | VCo , Ecast (Cctor _) e'
    | VCo , Eexplicit_cast _ _ e' | VCl , Eexplicit_cast _ _ e'
    | VCx , Eexplicit_cast _ _ e' => ty_eq (type_of e) (type_of e')
    | VCo , Einitlist _ None t => ty_eq (type_of e) t
    | VCl , Eopaque_ref n (Tref t) | VCx , Eopaque_ref n (Trv_ref t) =>
        ty_eq (type_of e) (type_of (Evar (localname.opaque n) t))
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
    | VCl , Ecast (Cderived2base _ (Tref t)) _ | VCx , Ecast (Cderived2base _ (Trv_ref t)) _
    | VCl , Ecast (Cbase2derived _ (Tref t)) _ | VCx , Ecast (Cbase2derived _ (Trv_ref t)) _ =>
        ty_eq (type_of e) t
    | VCo , Ecast (Cdynamic t) _ => ty_eq (type_of e) t
    | VCl , Ecast (Cdynamic (Tref t)) _ | VCx , Ecast (Cdynamic (Trv_ref t)) _ =>
        ty_eq (type_of e) t
    | VCl , Etypeid _ t => ty_eq (type_of e) t
    | VCo , Ethis t => ty_eq (type_of e) t
    | VCl , Eassign l _ _ => ty_eq (type_of e) (type_of l)
    | VCl , Eassign_op _ l _ _ => ty_eq (type_of e) (type_of l)
    | VCl , Epreinc e' _ | VCl , Epredec e' _
    | VCo , Epostinc e' _ | VCo , Epostdec e' _ => ty_eq (type_of e) (type_of e')
    | VCl , Esubscript _ _ t | VCx , Esubscript _ _ t => ty_eq (type_of e) t
    | VCl , Emember _ _ _ _ ty | VCx , Emember _ _ _ _ ty =>
        match drop_qualifiers ty with
        | Tref rty | Trv_ref rty => ty_eq (type_of e) rty
        | _ => ty_eq (type_of e) ty
        end
    | _ , Eif _ th el _ => ty_eq (type_of e) (type_of th) && ty_eq (type_of e) (type_of el)
    | _ , Eif2 _ _ _ th el _ => ty_eq (type_of e) (type_of th) && ty_eq (type_of e) (type_of el)
    | VCl , Ematerialize_temp e' _ | VCx , Ematerialize_temp e' _ =>
        ty_eq (type_of e) (type_of e')
    | _ , _ => true
    end.

  #[global] Arguments static_ok : simpl never.

  Definition glval_cat (e : Expr) : option vcat :=
    match valcat_of e with
    | Lvalue => Some VCl
    | Xvalue => Some VCx
    | Prvalue => None
    end.

  (** The mode of the evaluation of an expression of the value category
      [vc] ([wp_ptr]). *)
  Definition vcat_of (vc : ValCat) : vcat :=
    match vc with
    | Lvalue => VCl
    | Xvalue => VCx
    | Prvalue => VCo
    end.

  (** The pointer that a result gives: the location of a glvalue, or the
      value of a pointer operand. *)
  Definition res_ptr (r : res) : option ptr :=
    match r with
    | Rloc p _ | Rval (Vptr p) _ => Some p
    | _ => None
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

  (** *** Atomic operations ([logic/atomics.v]) *)

  (** The types whose values have one machine representation: for these
      types, [val_related] is the equality. The machine supports the atomic
      operations only on such types. *)
  Fixpoint nonraw_type (t : type) : bool :=
    match t with
    | Tqualified _ t | Trealigned _ t => nonraw_type t
    | _ => bool_decide (t <> Tbyte)
    end.

  (** The access type of an atomic operation: the type of the object that
      the first argument points to ([get_acc_type]). *)
  Definition atom_acc_type (es : list Expr) : option type :=
    match es with
    | e :: _ => if erase_qualifiers (type_of e) is Tptr t then Some t else None
    | nil => None
    end.

  Definition ao_is (ao s : AtomicOp) : bool := bool_decide (ao = s).

  (** The operations of [wp_atom_fetch_*_cst] and [wp_atom_*_fetch_cst]. *)
  Definition atom_fetch_fn (ao : AtomicOp) : option (bool * (Z -> Z -> Z)) :=
    if ao_is ao "__atomic_fetch_add" then Some (false, Z.add)
    else if ao_is ao "__atomic_fetch_sub" then Some (false, Z.sub)
    else if ao_is ao "__atomic_fetch_and" then Some (false, Z.land)
    else if ao_is ao "__atomic_fetch_xor" then Some (false, Z.lxor)
    else if ao_is ao "__atomic_fetch_or" then Some (false, Z.lor)
    else if ao_is ao "__atomic_fetch_nand" then Some (false, fun a b => Z.lnot (Z.land a b))
    else if ao_is ao "__atomic_add_fetch" then Some (true, Z.add)
    else if ao_is ao "__atomic_sub_fetch" then Some (true, Z.sub)
    else if ao_is ao "__atomic_and_fetch" then Some (true, Z.land)
    else if ao_is ao "__atomic_xor_fetch" then Some (true, Z.lxor)
    else if ao_is ao "__atomic_or_fetch" then Some (true, Z.lor)
    else if ao_is ao "__atomic_nand_fetch" then Some (true, fun a b => Z.lnot (Z.land a b))
    else None.

  (** The access types of the atomic stores: the stored value needs
      [has_type] from [has_type_prop], and the rule gives [anyR] of a scalar
      type. *)
  Definition atom_store_type (ty : type) : bool :=
    bool_decide (erase_qualifiers ty = ty) && nonptr_prim_type ty &&
    (if scalar_type ty is Some _ then true else false).

  (** The operation [ao] with the access type [ty] on the argument values
      [ws]. [None]: the machine does not support the operation, and loops.
      The stored values must not be raw ([primR]). Compare-exchange and the
      generic exchange are not supported. *)
  Definition atom_decode (ao : AtomicOp) (ty : type) (ws : list val) : option atom_op :=
    if nonraw_type ty then
      match ws with
      | [Vptr p; _] => if ao_is ao "__atomic_load_n" then Some (AOload p) else None
      | [Vptr p; _; v] =>
          if ao_is ao "__atomic_store_n" then
            if atom_store_type ty && negb (is_raw v) then Some (AOstore p v) else None
          else if ao_is ao "__atomic_exchange_n" then
            if nonptr_prim_type ty && negb (is_raw v) then Some (AOxchg p v) else None
          else
            match atom_fetch_fn ao , ty , v with
            | Some (post, f) , Tnum sz sgn , Vint n => Some (AOfetch post sz sgn f p n)
            | _ , _ , _ => None
            end
      | _ => None
      end
    else None.

  (** The type of the result of an atomic operation. *)
  Definition atom_ret_type (ao : AtomicOp) (ty : type) : type :=
    if ao_is ao "__atomic_store_n" then Tvoid else ty.

  (** The arithmetic of the atomic operations ([atomic_eval]). *)
  Definition atom_eval (info : abi.t) (sz : int_rank) (sgn : signed) (f : Z -> Z -> Z) (n1 n2 : Z) : Z :=
    let r := f n1 n2 in
    if sgn is Signed then to_signed (int_rank.bitsize info sz) r
    else to_unsigned (int_rank.bitsize info sz) r.

  (** One atomic step on the memory [m] with the access type [ty]: the new
      memory [m'] and the result [w]. The step uses only [mem_load] and
      [mem_store]. *)
  Definition atom_step (σ : genv) (m : mem) (ty : type) (op : atom_op) (m' : mem) (w : val) : Prop :=
    match op with
    | AOload p => mem_load σ m ty p w /\ m' = m
    | AOstore p v => mem_store σ m ty false p v m' /\ w = Vundef
    | AOxchg p v => mem_load σ m ty p w /\ mem_store σ m ty false p v m'
    | AOfetch post sz sgn f p n =>
        exists n0, mem_load σ m ty p (Vint n0) /\
          mem_store σ m ty false p (Vint (atom_eval (genv_abi σ) sz sgn f n0 n)) m' /\
          w = Vint (if post then atom_eval (genv_abi σ) sz sgn f n0 n else n0)
    end.

  (** The reference types that the machine supports: [Tref t] gives
      [Some (t, false)] and [Trv_ref t] gives [Some (t, true)]. The machine
      stores a reference as a mutable object of type
      [Tref (erase_qualifiers t)] ([wp_initialize]). Qualified reference
      types are not supported. *)
  Definition ref_type (qty : type) : option (type * bool) :=
    match qty with
    | Tref t => Some (t, false)
    | Trv_ref t => Some (t, true)
    | _ => None
    end.

  (** The parameter types that the machine supports: scalar types and
      reference types. *)
  Definition param_ok (t : type) : bool :=
    if scalar_type t is Some _ then true
    else if ref_type t is Some _ then true else false.

  (** The parameters of class type that the machine supports ([wp_arg]): an
      unqualified class [cls] whose destructor is not trivial in the running
      unit [tu]. Then the class is not trivially destructible in each unit
      that [tu] contains ([is_trivially_destructible]): there [cls] is
      unknown, incomplete, or the same <<struct>>. Thus [wp_args] destroys
      the argument object at the end of the full expression
      ([FreeTemps.delete_arg]) for each smaller unit. The machine loops at
      that destruction ([plan_free]). The trivially destructible classes are not
      supported: a smaller unit that does not know the class destroys their
      argument objects at the end of the full expression, the running unit
      immediately after the call. *)
  Definition class_param (tu : translation_unit) (t : type) : bool :=
    match t with
    | Tnamed cls =>
        match tu.(types) !! cls with
        | Some (Gstruct st) => negb st.(s_trivially_destructible)
        | _ => false
        end
    | _ => false
    end.
  #[global] Arguments class_param : simpl never.

  (** The parameter types of the calls in the running unit [tu]. *)
  Definition param_ok_in (tu : translation_unit) (t : type) : bool :=
    param_ok t || class_param tu t.

  (** The element type of an array type ([is_array_of]). *)
  Definition array_elem (aty : type) : option type :=
    match aty with
    | Tarray ety _ | Tincomplete_array ety | Tvariable_array ety _ => Some ety
    | _ => None
    end.

  (** The local arrays that the machine supports: the type [Tarray ety sz]
      (without qualifiers) with [0 < sz] and scalar elements. The result is
      the type at which the machine stores the elements ([scalar_type]),
      their constness and the size. Nested arrays and arrays of class type
      are not supported. *)
  Definition array_scalar (qty : type) : option (type * bool * N) :=
    match qty with
    | Tarray ety sz =>
        match scalar_type ety with
        | Some (ty, c) => if bool_decide (0 < sz)%N then Some (ty, c, sz) else None
        | None => None
        end
    | _ => None
    end.

  Definition fld_of (m : Member) : option fld_kind :=
    match scalar_type m.(mem_type) with
    | Some (ty, _) => Some (FKscalar ty)
    | None => match m.(mem_type) with
              | Tnamed cls => Some (FKclass cls)
              | _ => None
              end
    end.

  (** The classes whose objects the machine supports: a <<struct>> of
      positive size, with distinct field names and distinct (non-virtual)
      bases, whose fields have scalar types or unqualified class types
      ([fld_of]). The result is the name and the kind of each field. An
      aggregate initialization also needs no bases and no virtual functions.
      All bases are non-virtual: the AST type [Struct] cannot express a
      virtual base, and cpp2v rejects classes with virtual bases; the
      machine relies on that.
      The machine does not require that the class of a class field
      is supported: the constructor or destructor of an unsupported class
      loops. *)
  Definition struct_fields (st : Struct) : option (list (field_name.t * fld_kind)) :=
    if bool_decide (0 < st.(s_size))%N &&
       bool_decide (NoDup (mem_name <$> st.(s_fields))) &&
       bool_decide (NoDup (fst <$> st.(s_bases))) then
      mapM (fun m => pair m.(mem_name) <$> fld_of m) st.(s_fields)
    else None.

  (** The items of a destructor after its body: the fields, the last field
      first ([wpd_members]), the identity change [wp_revert_identity], then
      the bases, the last base first ([wpd_bases]), each after its identity
      change [wp_settle_identity] ([wpd_base]). *)
  Definition dtor_items (σ : genv) (cls : globname) (st : Struct)
      (flds : list (field_name.t * fld_kind)) : list dtor_item :=
    ((fun f => DIsub (o_field σ (Field cls f.1)) f.2) <$> rev flds) ++
    DIrevert ::
    mjoin ((fun b => [DIsettle b.1; DIsub (o_base σ cls b.1) (FKclass b.1)]) <$> rev st.(s_bases)).

  (** The initializer of the member [m] in [inits] ([wpi_members]): [Some
      None] if there is none, [None] if the rule does not support the
      initializers (indirect or more than one). *)
  Definition member_init (inits : list Initializer) (m : Member) : option (option Expr) :=
    match List.filter (fun i => match i.(init_path) with
                                | InitField x
                                | InitIndirect ((x,_) :: _) _ => bool_decide (m.(mem_name) = x)
                                | _ => false
                                end) inits with
    | nil => Some None
    | i :: nil => match i.(init_path) with
                  | InitField _ => Some (Some i.(init_init))
                  | _ => None
                  end
    | _ => None
    end.

  (** The initializer of the base [b] in [inits] ([wpi_bases]): exactly
      one initializer, without its [Eandclean] (the rule destroys the
      temporaries after [wp_unsettle_identity]). [None]: the rule is an
      [ERROR]. *)
  Definition base_init (inits : list Initializer) (b : globname) : option Expr :=
    match List.filter (fun i => bool_decide (i.(init_path) = InitBase b)) inits with
    | i :: nil => Some (match i.(init_init) with Eandclean e => e | e => e end)
    | _ => None
    end.

  (** The items of a constructor: the bases in order, the identity, then
      the fields in order. *)
  Definition ctor_items (inits : list Initializer) (st : Struct) : option (list init_item) :=
    bs ← mapM (fun b => IIbase b.1 <$> base_init inits b.1) st.(s_bases);
    fs ← mapM (fun m => IIfield m.(mem_type) m.(mem_name) <$> member_init inits m)
           st.(s_fields);
    Some (bs ++ IIident :: fs).

  (** The name of the destructor of the class [cls] ([wp_destroy_named]). *)
  Definition class_dtor (tu : translation_unit) (cls : globname) : option obj_name :=
    match tu.(types) !! cls with
    | Some (Gstruct s) => Some s.(s_dtor)
    | Some (Gunion u) => Some u.(u_dtor)
    | Some (Gopaque o) => Some o.(o_dtor)
    | _ => None
    end.

  (** The type of a call of a destructor ([wp_destructor]). *)
  Definition dtor_type (cls : globname) : type :=
    Tmember_func (Tnamed cls) (Tfunction (FunctionType Tvoid nil)).

  (** The initializers of the elements of an array of size [sz]
      ([wp_array_init_fill]). [None] if the rule has no initializers (the
      rule is [False]). *)
  Definition initlist_exprs (es : list Expr) (fill : option Expr) (sz : N) :
      option (list Expr) :=
    match (N.of_nat (length es) ?= sz)%N with
    | Lt => fill_initlist sz es <$> fill
    | Eq => Some es
    | Gt => None
    end.

  (** The types whose values are never [Vundef] ([has_type_prop]). The
      machine has no step for the lvalue-to-rvalue conversion of [Vundef] at
      one of these types.
      TODO: the enumerations and the member pointers are not here, because
      BRiCk does not give [v <> Vundef] from [has_type_prop v ty] for them
      (see the aborted lemma [has_type_prop_not_vundef] in
      [semantics/values.v]). For them, the machine reads an indeterminate
      value without undefined behavior. *)
  Definition init_checked (ty : type) : bool :=
    match drop_qualifiers ty with
    | Tptr _ | Tnullptr | Tref _ | Trv_ref _ | Tchar_ _ | Tbool | Tfloat_ _
    | Tnum _ _ => true
    | _ => false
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

  (** An arithmetic conversion ([convert] in [semantics/cast.v]). *)
  Definition m_convert (σ : genv) (tu : translation_unit) (from to : type)
      (w v' : val) : Prop :=
    m_integral σ tu from to w v' \/ m_float σ tu from to w v'.

  (** The computation of a compound assignment ([wp_lval_bop_assign]) and of
      an increment or a decrement ([inc_dec_op]): the conversion of the left
      value [w1] to [tl], the operation, and the conversion of the result to
      [to]. *)
  Definition m_arith (σ : genv) (m : mem) (tu : translation_unit) (o : BinOp)
      (from tl tr resT to : type) (w1 w2 w' : val) : Prop :=
    exists c r,
      m_convert σ tu from tl w1 c /\ m_binop σ m tu o tl tr resT c w2 r /\
      m_convert σ tu resT to r w'.

  (** The arithmetic types without enumerations. For these types,
      [representation_type] and [promote_integral] do not depend on the
      declarations of the translation unit. *)
  Definition arith_type (t : type) : bool :=
    match drop_qualifiers t with
    | Tnum _ _ | Tchar_ _ | Tbool | Tfloat_ _ => true
    | _ => false
    end.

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

  (** *** Function calls: the caller side

      This follows [wp_call] and [wp_args] for the functions of definite
      arity with scalar parameters. *)

  (** The result list of the items ([nd_seqs']): each finished item is put
      at its position in the results of the items after it. *)
  Fixpoint acc_insert (acc : call_acc) (ps : list ptr) : list ptr :=
    match acc with
    | nil => ps
    | (n, p, _) :: acc => acc_insert acc (firstn n ps ++ p :: skipn n ps)
    end.

  (** The temporaries of the items: the temporaries of an item come after
      the temporaries of the items after it ([Mbind]). *)
  Fixpoint acc_free (acc : call_acc) (free : FreeTemps.t) : FreeTemps.t :=
    match acc with
    | nil => free
    | (_, _, f) :: acc => acc_free acc (free >*> f)
    end.

  (** The immediate destructions of the arguments ([early_destroy]): the
      scalar parameters and the reference parameters are trivially
      destructible. The logic destroys the argument objects of class type
      ([class_param]) at the end of the full expression
      ([FreeTemps.delete_arg]), where the machine loops ([plan_free]). *)
  Definition call_ifree (ts : list type) (ps : list ptr) : FreeTemps.t :=
    FreeTemps.seqs_rev (omap (fun '(t, p) =>
      if param_ok t then Some (FreeTemps.delete None t p) else None) (zip ts ps)).

  (** The machine supports the calls of functions of definite arity with
      scalar parameters. The machine loops on other calls. *)
  Definition plan_ecall (vc : vcat) (tu : translation_unit) (ρ : region) (f : Expr)
      (es : list Expr) (rty : type) (K : list frame) : action :=
    match unptr (type_of f) with
    | Some fty0 =>
        let fty := normalize_type fty0 in
        match as_function fty with
        | Some ft =>
            match ft.(ft_arity) with
            | Ar_Definite =>
                if bool_decide (length ft.(ft_params) = length es) &&
                   forallb (param_ok_in tu) ft.(ft_params)
                then
                  let items := CIfun f :: map (fun '(t, e) => CIarg t e)
                                              (combine ft.(ft_params) es) in
                  Atau (Fargs (evaluation_order.order_of (language_version tu) OOCall)
                          tu ρ items nil (CallFin vc fty rty ft.(ft_params)), K)
                else Aloop
            | Ar_Variadic => Aloop
            end
        | None => Aloop
        end
    | None => Aloop
    end.

  (** The items of a call that initializes the object at [p] ([wp_init_call]),
      with the guard of [plan_ecall]. *)
  Definition plan_icall (tu : translation_unit) (ρ : region) (f : Expr)
      (es : list Expr) (p : ptr) : option focus :=
    match unptr (type_of f) with
    | Some fty0 =>
        let fty := normalize_type fty0 in
        match as_function fty with
        | Some ft =>
            match ft.(ft_arity) with
            | Ar_Definite =>
                if bool_decide (length ft.(ft_params) = length es) &&
                   forallb (param_ok_in tu) ft.(ft_params)
                then
                  let items := CIfun f :: map (fun '(t, e) => CIarg t e)
                                              (combine ft.(ft_params) es) in
                  Some (Fargs (evaluation_order.order_of (language_version tu) OOCall)
                          tu ρ items nil (CallIFin fty p ft.(ft_params)))
                else None
            | Ar_Variadic => None
            end
        | None => None
        end
    | None => None
    end.

  (** The function operand gives a pointer. An argument is a new object that
      the argument initializes ([wp_arg]). *)
  Definition plan_arg (tu : translation_unit) (ρ : region) (it : call_item)
      (K : list frame) : action :=
    match it with
    | CIfun e => Atau (Feval VCo tu ρ e, KFfunptr :: K)
    | CIarg ty e =>
        match scalar_type ty with
        | Some (ty', _) => Aalloc ty' (fun p => (Finitialize tu ρ ty p e, KFargobj p :: K))
        | None =>
            (* A reference parameter: the argument object holds the reference. *)
            match ref_type ty with
            | Some (t, rv) =>
                Aalloc (Tref (erase_qualifiers t)) (fun p =>
                  (Finitref tu ρ t rv p e, KFargobj p :: K))
            | None =>
                (* A parameter of class type ([class_param]): the machine
                   keeps the storage until the initialization claims it. *)
                match ty with
                | Tnamed cls =>
                    if class_param tu ty then
                      Aalloc_obj (Tnamed cls) (fun p =>
                        (Finitialize tu ρ ty p e, KFargcls ty p :: K))
                    else Aloop
                | _ => Aloop
                end
            end
        end
    (* The object of a member call ([read_arrow]): a pointer operand
       ([arrow]) or a glvalue. *)
    | CIobj true e =>
        match unptr (drop_qualifiers (type_of e)) with
        | Some t => Atau (Feval VCo tu ρ e, KFthis (erase_qualifiers t) :: K)
        | None => Aloop
        end
    | CIobj false e =>
        match glval_cat e with
        | Some vc => Atau (Feval vc tu ρ e, KFthis (erase_qualifiers (type_of e)) :: K)
        | None => Aloop
        end
    end.

  (** The evaluation of the items in the order [eo] ([eval]), then the call.
      For [nd], the machine picks any pending item. For [l_nd], the machine
      evaluates the first item, then the other items in the order [nd]. For
      [rl] (the assignment operators since C++17), the machine evaluates the
      items from the last to the first. *)
  Definition plan_args (eo : evaluation_order.t) (tu : translation_unit) (ρ : region)
      (pending : list call_item) (acc : call_acc) (fin : call_fin)
      (K : list frame) : action :=
    match pending with
    | nil =>
        match fin with
        | CallFin vc fty rty ts =>
            match acc_insert acc nil with
            | fp :: ps =>
                Atau (Fcall fty fp ps, KFcall_ret tu vc rty (call_ifree ts ps) (acc_free acc 1) :: K)
            | nil => Astuck
            end
        | CallMFin vc fty fp rty ts =>
            (* The first result is the object: the [this] argument. *)
            match acc_insert acc nil with
            | this :: ps =>
                Atau (Fcall fty fp (this :: ps),
                      KFcall_ret tu vc rty (call_ifree ts ps) (acc_free acc 1) :: K)
            | nil => Astuck
            end
        | CallGFin vc fty fp rty ts =>
            let ps := acc_insert acc nil in
            Atau (Fcall fty fp ps, KFcall_ret tu vc rty (call_ifree ts ps) (acc_free acc 1) :: K)
        | CallVFin vc tq cls fn fty rty ts =>
            match acc_insert acc nil with
            | this :: ps =>
                Atau (Fvcall tq cls fn fty this ps,
                      KFcall_ret tu vc rty (call_ifree ts ps) (acc_free acc 1) :: K)
            | nil => Astuck
            end
        | CallSFin vc fty fp rty ts =>
            (* The call does not get the object ([dispatch Static]). *)
            match acc_insert acc nil with
            | _ :: ps =>
                Atau (Fcall fty fp ps, KFcall_ret tu vc rty (call_ifree ts ps) (acc_free acc 1) :: K)
            | nil => Astuck
            end
        | CallCFin fty fp this ts =>
            (* A constructor returns a <<void>> object; the initialization
               gives only the temporaries ([KFdiscard]). *)
            let ps := acc_insert acc nil in
            Atau (Fcall fty fp (this :: ps),
                  KFcall_ret tu VCo Tvoid (call_ifree ts ps) (acc_free acc 1) :: KFdiscard :: K)
        | CallIFin fty p ts =>
            match acc_insert acc nil with
            | fp :: ps =>
                Atau (Fcall fty fp ps, KFinit_ret tu p (call_ifree ts ps) (acc_free acc 1) :: K)
            | nil => Astuck
            end
        | CallMIFin fty fp p ts =>
            match acc_insert acc nil with
            | this :: ps =>
                Atau (Fcall fty fp (this :: ps),
                      KFinit_ret tu p (call_ifree ts ps) (acc_free acc 1) :: K)
            | nil => Astuck
            end
        | CallVIFin tq cls fn fty p ts =>
            match acc_insert acc nil with
            | this :: ps =>
                Atau (Fvcall tq cls fn fty this ps,
                      KFinit_ret tu p (call_ifree ts ps) (acc_free acc 1) :: K)
            | nil => Astuck
            end
        | CallSIFin fty fp p ts =>
            match acc_insert acc nil with
            | _ :: ps =>
                Atau (Fcall fty fp ps, KFinit_ret tu p (call_ifree ts ps) (acc_free acc 1) :: K)
            | nil => Astuck
            end
        | CallGIFin fty fp p ts =>
            let ps := acc_insert acc nil in
            Atau (Fcall fty fp ps, KFinit_ret tu p (call_ifree ts ps) (acc_free acc 1) :: K)
        end
    | it :: post =>
        match eo with
        | evaluation_order.nd =>
            Apure (fun c' => exists pre it' post',
              pending = pre ++ it' :: post' /\
              c' = (Farg tu ρ it',
                    KFargs evaluation_order.nd tu ρ (pre ++ post') acc (length pre) fin :: K))
        | evaluation_order.l_nd =>
            Atau (Farg tu ρ it, KFargs evaluation_order.nd tu ρ post acc 0 fin :: K)
        (* [rl]: the last pending item first ([seqs (rev es)]). *)
        | evaluation_order.rl =>
            Atau (Farg tu ρ (List.last post it),
                  KFargs evaluation_order.rl tu ρ (removelast pending) acc (length post) fin :: K)
        end
    end.

  (** The arguments of an atomic operation: [acc_insert] and [acc_free] for
      values. *)
  Fixpoint vacc_insert (acc : list (nat * val * FreeTemps.t)) (vs : list val) : list val :=
    match acc with
    | nil => vs
    | (n, v, _) :: acc => vacc_insert acc (firstn n vs ++ v :: skipn n vs)
    end.

  Fixpoint vacc_free (acc : list (nat * val * FreeTemps.t)) (free : FreeTemps.t) : FreeTemps.t :=
    match acc with
    | nil => free
    | (_, _, f) :: acc => vacc_free acc (free >*> f)
    end.

  (** This follows [wp_operand_atomic]: the arguments in the order [nd]
      ([nd_seqs']), as [plan_args]. *)
  Definition plan_atom_args (tu : translation_unit) (ρ : region) (ao : AtomicOp) (ty : type)
      (pending : list Expr) (acc : list (nat * val * FreeTemps.t)) (K : list frame) : action :=
    match pending with
    | nil => Atau (Fatom ao ty (vacc_insert acc nil) (vacc_free acc 1), K)
    | _ :: _ =>
        Apure (fun c' => exists pre e post,
          pending = pre ++ e :: post /\
          c' = (Feval VCo tu ρ e, KFatom_arg tu ρ ao ty (pre ++ post) acc (length pre) :: K))
    end.

  (** This follows [wp_lval_bop_assign]. The machine supports the arithmetic
      types without enumerations ([arith_type]) only. Thus, the types that
      [convert_type_op] gives do not depend on the declarations of the unit. *)
  Definition plan_assign_op (tu : translation_unit) (ρ : region) (o : BinOp)
      (l r : Expr) (ty : type) (K : list frame) : action :=
    let from := unrealign_head (type_of l) in
    let to := unrealign_head ty in
    if is_ptr_type from then
      (* <<p += n>> and <<p -= n>>: [convert_type_op] gives [(from, tr, from)],
         and the conversions of the rule are the identity. *)
      match to_operator_equal o, scalar_type (erase_qualifiers ty),
            convert_type_op tu o from (type_of r) with
      | Some oo, Some (sty, _), Some (tl, tr, resT) =>
          if arith_type (type_of r) && bool_decide (tl = from) && bool_decide (resT = from) &&
             bool_decide (erase_qualifiers from = sty) &&
             bool_decide (erase_qualifiers to = sty) then
            plan2 (evaluation_order.order_of (language_version tu) oo)
              (Feval VCl tu ρ l) (Feval VCo tu ρ r) (Oassign_ptr tu o sty from tr) K
          else Aloop
      | _, _, _ => Aloop
      end
    else
    match to_operator_equal o, scalar_type (erase_qualifiers ty),
          convert_type_op tu o from (type_of r) with
    | Some oo, Some (sty, _), Some (tl, tr, resT) =>
        if arith_type from && arith_type (type_of r) && arith_type tl &&
           arith_type to && bool_decide (erase_qualifiers from = sty) &&
           bool_decide (erase_qualifiers to = sty) then
          plan2 (evaluation_order.order_of (language_version tu) oo)
            (Feval VCl tu ρ l) (Feval VCo tu ρ r) (Oassign_op tu o sty from tl tr resT to) K
        else Aloop
    | _, _, _ => Aloop
    end.

  (** This follows [pre_op] and [post_op]. The machine supports the
      arithmetic types without enumerations ([arith_type]) only.
      TODO: support the increment and the decrement of pointers. *)
  Definition plan_incdec (tu : translation_unit) (ρ : region) (o : BinOp) (e : Expr)
      (pre : bool) (K : list frame) : action :=
    let t := unrealign_head (erase_qualifiers (type_of e)) in
    if is_ptr_type t then
      match scalar_type (erase_qualifiers (type_of e)) with
      | Some (sty, _) => Atau (Feval VCl tu ρ e, KFincdec_ptr tu o sty pre :: K)
      | None => Aloop
      end
    else
    match scalar_type (erase_qualifiers (type_of e)), promote_integral tu t with
    | Some (sty, _), Some ity =>
        if arith_type t && arith_type ity then
          Atau (Feval VCl tu ρ e, KFincdec tu o sty t ity pre :: K)
        else Aloop
    | _, _ => Aloop
    end.

  (** This follows [wp_lval_subscript] ([xv = false]) and
      [wp_xval_subscript] ([xv = true]). The base is evaluated in the mode of
      its value category ([subscript_scheme] and [wp_ptr]). *)
  Definition plan_esubscript (xv : bool) (tu : translation_unit) (ρ : region)
      (e i : Expr) (t : type) (K : list frame) : action :=
    let eo := evaluation_order.order_of (language_version tu) OOSubscript in
    match subscript_scheme e i with
    | Some (side, vc, _) =>
        if xv && bool_decide (vc <> Xvalue) then Aloop
        else if side then
          plan2 eo (Feval (vcat_of vc) tu ρ e) (Feval VCo tu ρ i) (Osubscript true (type_of i) t) K
        else
          plan2 eo (Feval VCo tu ρ e) (Feval (vcat_of vc) tu ρ i) (Osubscript false (type_of e) t) K
    | None => Aloop
    end.

  (** This follows [read_arrow]: the evaluation of the object of a member
      access, then the frame [fr]. *)
  Definition plan_arrow (arrow : bool) (tu : translation_unit) (ρ : region) (a : Expr)
      (fr : frame) (K : list frame) : action :=
    if arrow then
      match unptr (drop_qualifiers (type_of a)) with
      | Some _ => Atau (Feval VCo tu ρ a, fr :: K)
      | None => Aloop
      end
    else
      match glval_cat a with
      | Some vc => Atau (Feval vc tu ρ a, fr :: K)
      | None => Aloop
      end.

  (** This follows [wp_lval_member] and [wp_xval_member]. *)
  Definition plan_emember (xv : bool) (tu : translation_unit) (ρ : region) (arrow : bool)
      (a : Expr) (m : atomic_name) (ty : type) (K : list frame) : action :=
    match arrow_aggregate_type arrow (decltype_of_expr a) with
    | Some (vc, _, nm) =>
        if xv then
          if negb arrow && bool_decide (vc = Xvalue) &&
             bool_decide (decltype.to_valcat ty = Prvalue)
          then Atau (Feval VCx tu ρ a, KFmember nm m ty :: K)
          else Aloop
        else plan_arrow arrow tu ρ a (KFmember nm m ty) K
    | None => Aloop
    end.

  (** This follows [wp_ignore_obj] ([Emember_ignore]): the object, then [e]
      in the mode [vc]. *)
  Definition plan_ignore (vc : vcat) (tu : translation_unit) (ρ : region) (arrow : bool)
      (obj e : Expr) (K : list frame) : action :=
    let ot := if arrow then erase_qualifiers <$> unptr (drop_qualifiers (type_of obj)) else None in
    plan_arrow arrow tu ρ obj (KFignore ot vc tu ρ e) K.

  (** *** Bit-fields ([logic/expr_bitfield.v]) *)

  (** The machine accesses the bit-field [d] only if the program describes
      it ([bitfield_lookup]) with a width that is not zero. *)
  Definition bf_ok (σ : genv) (d : bf_designator) : bool :=
    bool_decide (bitfield_lookup (genv_tu σ) d.(bfd_cls) d.(bfd_field) = Some d.(bfd_info)) &&
    bool_decide (d.(bfd_info).(bf_width) <> 0)%N.

  (** The glvalues that can be bit-fields ([wp_bitfield_glval]). *)
  Definition plan_bf (σ : genv) (tu : translation_unit) (ρ : region) (e : Expr)
      (K : list frame) : action :=
    match e with
    | Ebitfield arrow a f ty =>
        match arrow_aggregate_type arrow (decltype_of_expr a) with
        | Some (_, _, cls) =>
            match bitfield_lookup tu cls f with
            | Some info =>
                if bitfield_expr.info_ok (genv_abi σ) info ty then
                  let ot := if arrow then erase_qualifiers <$> unptr (drop_qualifiers (type_of a))
                            else None in
                  plan_arrow arrow tu ρ a (KFbf_field ot (Build_bf_designator cls f info)) K
                else Aloop
            | None => Aloop
            end
        | None => Aloop
        end
    | Ebf_glvalue e' =>
        match glval_cat e' with
        | Some vc => Atau (Feval vc tu ρ e', KFbf_glvalue :: K)
        | None => Aloop
        end
    | Ebf_andclean e' => Atau (Fbf tu ρ e', KFclean tu :: K)
    | Ebf_comma e1 e2 => Atau (Fdiscard tu ρ e1, KFbf_comma tu ρ e2 :: K)
    | Ebf_if tst th el _ => Atau (Feval VCo tu ρ tst, KFbf_cond (type_of tst) tu ρ th el :: K)
    | Ebf_assign l r ty =>
        if bool_decide (erase_qualifiers (type_of r) = erase_qualifiers ty) then
          plan2 (evaluation_order.order_of (language_version tu) OOEqual)
            (Fbf tu ρ l) (Feval VCo tu ρ r) (Obf_assign (erase_qualifiers ty)) K
        else Aloop
    | _ => Aloop
    end.

  (** This follows [wp_lval_temp] and [wp_xval_temp] for a temporary of
      scalar type or of class type: the allocation of the temporary, its
      initialization, then its location ([KFtemp]). The machine keeps the
      storage of a class object ([Aalloc_obj]) until the initialization
      claims it. The machine loops on the temporaries of other types. *)
  Definition plan_temp (tu : translation_unit) (ρ : region) (e : Expr)
      (K : list frame) : action :=
    match scalar_type (type_of e) with
    | Some (ty, _) =>
        Aalloc ty (fun p => (Finitialize tu ρ (type_of e) p e, KFtemp (type_of e) p :: K))
    | None =>
        match decompose_type (type_of e) with
        | (_, Tnamed cls) =>
            Aalloc_obj (Tnamed cls) (fun p =>
              (Finitialize tu ρ (type_of e) p e, KFtemp (type_of e) p :: K))
        | _ => Aloop
        end
    end.

  (** This follows [wp_cond2]. The machine puts the common operand in a new
      temporary [p], as [plan_temp] does, and binds [p] to
      [localname.anon n]. *)
  Definition plan_cond2 (vc : vcat) (tu : translation_unit) (ρ : region) (n : N)
      (common tst th el : Expr) (ty : type) (K : list frame) : action :=
    let k p := KFcond2 vc tu (Rbind (localname.anon n) p ρ) tst th el ty p :: K in
    match scalar_type (type_of common) with
    | Some (sty, _) =>
        Aalloc sty (fun p => (Finitialize tu ρ (type_of common) p common, k p))
    | None =>
        match decompose_type (type_of common) with
        | (_, Tnamed cls) =>
            Aalloc_obj (Tnamed cls) (fun p =>
              (Finitialize tu ρ (type_of common) p common, k p))
        | _ => Aloop
        end
    end.

  (** This follows [wp_initialize] for a reference of type [Tref t]
      ([rv = false]: the initializer is a glvalue, [wp_glval]) or [Trv_ref t]
      ([rv = true]: [wp_xval]). A well-typed initializer has the referenced
      type. *)
  Definition plan_initref (tu : translation_unit) (ρ : region) (t : type) (rv : bool)
      (p : ptr) (e : Expr) (K : list frame) : action :=
    if ty_eq (type_of e) t then
      match (if rv then Some VCx else glval_cat e) with
      | Some vc => Atau (Feval vc tu ρ e, KFinit_ref (erase_qualifiers t) p :: K)
      | None => Aloop
      end
    else Aloop.

  (** The location of the result object of the running function ([wp_return]
      lets the machine pick it): the object that the caller initializes with
      the call ([KFinit_ret], [wp_init_call]). The first [KFcall] frame is
      the end of the running function; the next frame is the frame of the
      caller. [None] if the caller does not initialize an object with the
      call. *)
  Fixpoint ret_slot (K : list frame) : option ptr :=
    match K with
    | KFcall _ _ :: KFinit_ret _ p _ _ :: _ => Some p
    | KFcall _ _ :: _ => None
    | _ :: K => ret_slot K
    | nil => None
    end.

  (** This follows [wp_return] for a result of class type: the machine
      initializes the result object at the location that the caller gives
      ([ret_slot]). The machine loops if the caller does not give one. *)
  Definition plan_return_class (tu : translation_unit) (ρ : region) (rty : type)
      (e : Expr) (K : list frame) : action :=
    match decompose_type rty , ret_slot K with
    | (_, Tnamed _) , Some p => Atau (Finitialize tu ρ rty p e, KFreturn tu p :: K)
    | _ , _ => Aloop
    end.

  (** This follows [wp_return] for the results that are not scalars: a
      reference ([Finitref]), <<void>>, and class types
      ([plan_return_class]). The result object of type
      <<void>> holds no value: the machine discards the value of the operand
      ([wp_initialize]). A qualified <<void>> result type is not supported. *)
  Definition plan_return_other (tu : translation_unit) (ρ : region) (rty : type)
      (e : Expr) (K : list frame) : action :=
    match ref_type rty with
    | Some (t, rv) =>
        Aalloc (Tref (erase_qualifiers t)) (fun p =>
          (Finitref tu ρ t rv p e, KFreturn tu p :: K))
    | None =>
        match rty with
        | Tvoid => Aalloc Tvoid (fun p => (Feval VCo tu ρ e, KFdiscard :: KFreturn tu p :: K))
        | _ => plan_return_class tu ρ rty e K
        end
    end.

  (** [is_vstruct σ cls]: [cls] is a class with virtual bases. *)
  Definition is_vstruct (σ : genv) (cls : globname) : bool :=
    match glob_def σ cls with
    | Some (Gvstruct _) => true
    | _ => false
    end.

  Section plan.
    Context (σ : genv).

    (** This follows [wp_mcall] with [dispatch Direct]: the object, then the
        arguments in the order [eo], then the call of the code at [fp] with
        the object pointer as the first argument ([this]). The type of the
        call is [Tmember_func this_ty fty]. The machine supports the methods
        of definite arity with scalar parameters. *)
    Definition plan_mcall (vc : vcat) (tu : translation_unit) (ρ : region)
        (eo : evaluation_order.t) (arrow : bool) (obj : Expr) (fp : ptr)
        (this_ty fty : type) (es : list Expr) (rty : type) (K : list frame) : action :=
      match as_function fty with
      | Some ft =>
          match ft.(ft_arity) with
          | Ar_Definite =>
              if bool_decide (length ft.(ft_params) = length es) &&
                 forallb (param_ok_in tu) ft.(ft_params)
              then
                let items := CIobj arrow obj :: map (fun '(t, e) => CIarg t e)
                                                     (combine ft.(ft_params) es) in
                Atau (Fargs eo tu ρ items nil
                        (CallMFin vc (Tmember_func this_ty fty) fp rty ft.(ft_params)), K)
              else Aloop
          | Ar_Variadic => Aloop
          end
      | None => Aloop
      end.

    (** This follows the rules for [Emember_call] with a direct dispatch.
        The machine loops on the other member calls. *)
    Definition plan_emcall (vc : vcat) (tu : translation_unit) (ρ : region) (arrow : bool)
        (fn : obj_name) (fty0 : type) (obj : Expr) (es : list Expr) (rty : type)
        (K : list frame) : action :=
      match arrow_aggregate_type arrow (decltype_of_expr obj) with
      | Some (_, cv, nm) =>
          plan_mcall vc tu ρ (evaluation_order.order_of (language_version tu) OOCall)
            arrow obj (_global (resolve:=σ) fn) (tqualified cv (Tnamed nm))
            (normalize_type fty0) es rty K
      | None => Aloop
      end.

    (** This follows [wp_mcall] with the dispatch [fin]: the object, then
        the arguments in the order [eo], then the end [fin] of the call
        ([CallVFin] or [CallSFin]). The guard is the guard of
        [plan_mcall]. *)
    Definition plan_mcall_fin (tu : translation_unit) (ρ : region)
        (eo : evaluation_order.t) (arrow : bool) (obj : Expr) (fty : type)
        (es : list Expr) (fin : list type -> call_fin) (K : list frame) : action :=
      match as_function fty with
      | Some ft =>
          match ft.(ft_arity) with
          | Ar_Definite =>
              if bool_decide (length ft.(ft_params) = length es) &&
                 forallb (param_ok_in tu) ft.(ft_params)
              then
                let items := CIobj arrow obj :: map (fun '(t, e) => CIarg t e)
                                                     (combine ft.(ft_params) es) in
                Atau (Fargs eo tu ρ items nil (fin ft.(ft_params)), K)
              else Aloop
          | Ar_Variadic => Aloop
          end
      | None => Aloop
      end.

    (** This follows the rules for [Emember_call] with a virtual or a static
        dispatch ([dispatch]). A virtual call dispatches on the dynamic type
        of the object after the evaluation of the arguments ([Fvcall]). A
        static member function does not get the object. The machine loops on
        a virtual call whose object expression is a conversion to a virtual
        base ([receiver_shape_of]): it does not model virtual bases. *)
    Definition plan_emcall_vs (vc : vcat) (tu : translation_unit) (ρ : region)
        (arrow : bool) (ct : dispatch_type) (fn : obj_name) (fty0 : type) (obj : Expr)
        (es : list Expr) (rty : type) (K : list frame) : action :=
      match arrow_aggregate_type arrow (decltype_of_expr obj) with
      | Some (_, cv, nm) =>
          match ct with
          | Virtual =>
              match receiver_shape_of Virtual obj, decompose_type (tqualified cv (Tnamed nm)) with
              | RPlain, (tq, Tnamed cls) =>
                  plan_mcall_fin tu ρ (evaluation_order.order_of (language_version tu) OOCall)
                    arrow obj (normalize_type fty0) es
                    (CallVFin vc tq cls fn (normalize_type fty0) rty) K
              | _, _ => Aloop
              end
          | Static =>
              plan_mcall_fin tu ρ (evaluation_order.order_of (language_version tu) OOCall)
                arrow obj (normalize_type fty0) es
                (CallSFin vc (normalize_type fty0) (_global (resolve:=σ) fn) rty) K
          | Direct => plan_emcall vc tu ρ arrow fn fty0 obj es rty K
          end
      | None => Aloop
      end.

    (** This follows [wp_operator_call] for an implementation by a function
        ([operator_impl.Func]) or by a method with a direct dispatch. The
        machine supports functions and methods of definite arity with scalar
        parameters, and an operator with at least one operand. The machine
        loops on the other operator calls. *)
    Definition plan_opcall (vc : vcat) (tu : translation_unit) (ρ : region)
        (oo : OverloadableOperator) (oi : operator_impl.t obj_name type)
        (es : list Expr) (rty : type) (K : list frame) : action :=
      let eo := evaluation_order.order_of (language_version tu) oo in
      match oi with
      | operator_impl.Func fn fty0 =>
          let fty := normalize_type fty0 in
          match as_function fty with
          | Some ft =>
              match ft.(ft_arity) with
              | Ar_Definite =>
                  if bool_decide (length ft.(ft_params) = length es) &&
                     negb (bool_decide (es = nil)) &&
                     forallb (param_ok_in tu) ft.(ft_params)
                  then
                    Atau (Fargs eo tu ρ (map (fun '(t, e) => CIarg t e) (combine ft.(ft_params) es))
                            nil (CallGFin vc fty (_global (resolve:=σ) fn) rty ft.(ft_params)), K)
                  else Aloop
              | Ar_Variadic => Aloop
              end
          | None => Aloop
          end
      | operator_impl.MFunc fn Direct fty0 =>
          match es with
          | eobj :: es =>
              plan_mcall vc tu ρ eo false eobj (_global (resolve:=σ) fn) (type_of eobj)
                (normalize_type fty0) es rty K
          | nil => Aloop
          end
      | operator_impl.MFunc fn Virtual fty0 =>
          match es with
          | eobj :: es =>
              match receiver_shape_of Virtual eobj, decompose_type (type_of eobj) with
              | RPlain, (tq, Tnamed cls) =>
                  plan_mcall_fin tu ρ eo false eobj (normalize_type fty0) es
                    (CallVFin vc tq cls fn (normalize_type fty0) rty) K
              | _, _ => Aloop
              end
          | nil => Aloop
          end
      | operator_impl.MFunc _ _ _ => Aloop
      end.

    (** A new-expression for an object of the scalar type [aty] with the
        allocation function [new_fn] ([wp_operand_new] and
        [wp_operand_non_allocating_new]; the latter has [pa = false]): the
        arguments in the order [nd] ([wp_args]), the call, then [KFnew].
        The implicit arguments are the size and the alignment of [aty]
        ([new_implicits]). The machine supports the allocation functions of
        definite arity with the parameter types of [param_ok_in]. It does
        not support the default initialization of a <<const>> object. *)
    Definition plan_new (tu : translation_unit) (ρ : region) (new_fn : name * type)
        (es : list Expr) (pa : bool) (aty : type) (oinit : option Expr)
        (K : list frame) : action :=
      match scalar_type aty , size_of σ aty , align_of (σ:=σ) aty with
      | Some (_, c) , Some sz , Some al =>
          if (if oinit is None then c else false) then Aloop else
          let nfty := normalize_type new_fn.2 in
          match as_function nfty with
          | Some ft =>
              match ft.(ft_arity) with
              | Ar_Definite =>
                  let es' := new_implicits tu.(abi) pa sz al ++ es in
                  if bool_decide (length ft.(ft_params) = length es') &&
                     forallb (param_ok_in tu) ft.(ft_params)
                  then
                    Atau (Fargs evaluation_order.nd tu ρ
                            (map (fun '(t, e) => CIarg t e) (combine ft.(ft_params) es')) nil
                            (CallGFin VCo nfty (_global new_fn.1) (Tptr Tvoid) ft.(ft_params)),
                          KFnew tu ρ aty oinit :: K)
                  else Aloop
              | Ar_Variadic => Aloop
              end
          | None => Aloop
          end
      | _ , _ , _ => Aloop
      end.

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
      | Ecast Cl2r_bitfield e => Atau (Fbf tu ρ e, KFbf_l2r (erase_qualifiers (type_of e)) :: K)
      | Ecast Cint2bool e => Atau (Feval VCo tu ρ e, KFint2bool (type_of e) :: K)
      | Ecast Cptr2bool e => Atau (Feval VCo tu ρ e, KFptr2bool :: K)
      | Ecast (Cintegral t) e => Atau (Feval VCo tu ρ e, KFintegral tu (type_of e) t :: K)
      | Ecast Cfloat2bool e => Atau (Feval VCo tu ρ e, KFfloat tu (type_of e) Tbool :: K)
      | Ecast (Cfloat2int t) e | Ecast (Cint2float t) e | Ecast (Cfloat t) e =>
          Atau (Feval VCo tu ρ e, KFfloat tu (type_of e) t :: K)
      | Ecast (Cnull2ptr _) e => Atau (Fdiscard tu ρ e, KFconst (Vptr nullptr) :: K)
      | Ecast (Cnull2memberptr (Tmember_pointer (Tnamed cls) _)) e =>
          Atau (Fdiscard tu ρ e, KFconst (Vmember_ptr cls None) :: K)
      | Ecast C2void e => Atau (Fdiscard tu ρ e, KFconst Vundef :: K)
      | Ecast (Cbitcast _) e => Atau (Feval VCo tu ρ e, K)
      | Ecast Cfun2ptr e | Ecast (Cbuiltin2fun _) e => Atau (Feval VCl tu ρ e, KFaddrof :: K)
      | Ecast (Cderived2base path (Tptr ty)) e =>
          match drop_qualifiers <$> unptr (type_of e), drop_qualifiers ty with
          | Some (Tnamed derived) , Tnamed base =>
              match derived_to_base_ty (σ:=σ) derived (path ++ [Tnamed base]) with
              | Some off => Atau (Feval VCo tu ρ e, KFoffset off :: K)
              | None => Aloop
              end
          | _ , _ => Aloop
          end
      | Ecast (Cbase2derived path (Tptr ty)) e =>
          match drop_qualifiers <$> unptr (type_of e), drop_qualifiers ty with
          | Some (Tnamed base) , Tnamed derived =>
              match base_to_derived_ty (σ:=σ) derived (path ++ [Tnamed base]) with
              | Some off => Atau (Feval VCo tu ρ e, KFoffset off :: K)
              | None => Aloop
              end
          | _ , _ => Aloop
          end
      (* This follows [wp_operand_cast_dynamic_ptr] and
         [wp_operand_cast_dynamic_void]: the operand, then [KFdyncast]. *)
      | Ecast (Cdynamic (Tptr ty)) e =>
          match drop_qualifiers <$> unptr (type_of e), drop_qualifiers ty with
          | Some (Tnamed src) , Tnamed target =>
              Atau (Feval VCo tu ρ e, KFdyncast src (Some target) :: K)
          | Some (Tnamed src) , Tvoid => Atau (Feval VCo tu ρ e, KFdyncast src None :: K)
          | _ , _ => Aloop
          end
      | Ecast Carray2ptr e =>
          match glval_cat e with
          | Some vc => Atau (Feval vc tu ρ e, KFaddrof :: K)
          | None => Aloop
          end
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
      | Eif2 n common tst th el ty => plan_cond2 VCo tu ρ n common tst th el ty K
      | Eimplicit e => Atau (Feval VCo tu ρ e, K)
      | Eandclean e => Atau (Feval VCo tu ρ e, KFclean tu :: K)
      | Ecast (Cnoop _) e => Atau (Feval VCo tu ρ e, K)
      | Efloat f v => Atau (Fret (Rval (Vfloat f v) 1), K)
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
          (* The static check of [static_ok] for this expression is here,
             because <<size_t>> comes from the ABI. *)
          if ty_eq (type_of e) (abi.size_t_type (genv_abi σ)) then
            match size_of σ (drop_reference (match ety with inl t => t | inr e => type_of e end)) with
            | Some n =>
                (* A size that is not a value of <<size_t>> is undefined behavior. *)
                Apure (fun c' => has_type_prop (Vn n) (abi.size_t_type (genv_abi σ)) /\
                                 c' = (Fret (Rval (Vn n) 1), K))
            | None => Aloop
            end
          else Aloop
      | Ealignof ety _ =>
          if ty_eq (type_of e) (abi.size_t_type (genv_abi σ)) then
            match align_of (σ:=σ) (drop_reference (match ety with inl t => t | inr e => type_of e end)) with
            | Some n =>
                Apure (fun c' => has_type_prop (Vn n) (abi.size_t_type (genv_abi σ)) /\
                                 c' = (Fret (Rval (Vn n) 1), K))
            | None => Aloop
            end
          else Aloop
      | Ecall f es => plan_ecall VCo tu ρ f es (type_of (Ecall f es)) K
      | Epostinc e ty => plan_incdec tu ρ Badd e false K
      | Epostdec e ty => plan_incdec tu ρ Bsub e false K
      | Emember_ignore arrow obj e => plan_ignore VCo tu ρ arrow obj e K
      | Emember_call arrow (inl (fn, Direct, fty)) obj es =>
          plan_emcall VCo tu ρ arrow fn fty obj es (type_of e) K
      | Emember_call arrow (inl (fn, ct, fty)) obj es =>
          plan_emcall_vs VCo tu ρ arrow ct fn fty obj es (type_of e) K
      | Eoperator_call oo oi es => plan_opcall VCo tu ρ oo oi es (type_of e) K
      | Ethis _ => Atau (Fret (Rval (Vptr (_this ρ)) 1), K)
      (* This follows [wp_operand_atomic]: the arguments in the order [nd],
         then the operation ([Fatom]). The machine supports the arguments
         whose types have one representation ([nonraw_type]). *)
      | Eatomic ao es _ =>
          match atom_acc_type es with
          | Some acc =>
              if forallb (fun e => nonraw_type (type_of e)) es &&
                 ty_eq (type_of e) (atom_ret_type ao acc)
              then Atau (Fatom_args tu ρ ao acc es nil, K)
              else Aloop
          | None => Aloop
          end
      (* This follows [wp_operand_initlist_default]. The pointer types are
         not supported: BRiCk does not give [has_type] for the null pointer
         at each pointer type. *)
      | Einitlist nil None t =>
          match get_default t with
          | Some v =>
              if nonptr_prim_type t then
                Aassume (has_type_prop v (drop_qualifiers t)) (Fret (Rval v 1), K)
              else Aloop
          | None => Aloop
          end
      (* This follows [wp_operand_initlist_prim]. *)
      | Einitlist (e :: nil) None t =>
          if prim_initializable t && ty_eq (type_of e) t then Atau (Feval VCo tu ρ e, K)
          else Aloop
      (* This follows [wp_operand_pseudo_destructor] and
         [wp_operand_pseudo_destructor_arrow]: the evaluation of the object,
         then the result [Vvoid]. *)
      | Enew new_fn es (new_form.Allocating pa) aty None oinit =>
          plan_new tu ρ new_fn es pa aty oinit K
      | Enew new_fn es new_form.NonAllocating aty None oinit =>
          plan_new tu ρ new_fn es false aty oinit K
      | Epseudo_destructor arrow t e =>
          if pseudo_dtor_type t then
            match (if arrow then (Ederef e <$> unptr (type_of e)) else Some e) with
            | Some e' =>
                match glval_cat e' with
                | Some vc => Atau (Feval vc tu ρ e', KFdiscard :: KFconst Vvoid :: K)
                | None => Aloop
                end
            | None => Aloop
            end
          else Aloop
      | _ => Aloop
      end.

    (** A cast of a glvalue to a base or a derived class
        ([wp_lval_cast_derived2base], [wp_lval_cast_base2derived] and the
        rules for xvalues): the evaluation of the operand as a glvalue, then
        the location moves by the offset [off] ([KFoffset_loc]). The rule
        is [False] if there is no offset. The new location must be a valid
        reference to an object of the result type [ty] ([mem_ref]), else
        there is no step: a cast to a derived class of an object that is
        not a base subobject of such an object is undefined behavior
        ([expr.static.cast]). *)
    Definition plan_glcast (tu : translation_unit) (ρ : region) (ty : type) (off : option offset)
        (e : Expr) (K : list frame) : action :=
      match off , glval_cat e with
      | Some off , Some vc => Atau (Feval vc tu ρ e, KFoffset_loc ty off :: K)
      | _ , _ => Aloop
      end.

    (** The result of a <<dynamic_cast>> for the derivation [mdc] of the
        operand ([with_mdc]): [dyncast] for a cast to the class [target]
        ([Some target]); for a cast to <<void>> ([None]) the most-derived
        object ([wp_operand_cast_dynamic_void]). [Some None]: the cast fails.
        [None]: the result is not determined, and the machine loops. The
        machine does not model virtual bases: it loops on a result that is
        not at a static offset ([DcPhase], [VbPath]). *)
    Definition dyncast_res (mdc : list globname) (target : option globname)
        : option (option offset) :=
      match target with
      | Some target =>
          match dyncast (σ:=σ) mdc target with
          | Some (Some (DcOffset off)) => Some (Some off)
          | Some None => Some None
          | _ => None
          end
      | None =>
          match mdc with
          | most_derived :: path =>
              match path_shape_of (genv_tu σ) most_derived path with
              | Some NvPath => Some (Some (base_to_derived (σ:=σ) most_derived path))
              | _ => None
              end
          | nil => None
          end
      end.

    (** A <<dynamic_cast>> of a glvalue to a reference
        ([wp_lval_cast_dynamic_ref], [wp_xval_cast_dynamic_ref]): the
        evaluation of the operand as a glvalue, then [KFdyncast_loc]. *)
    Definition plan_dyncast_ref (tu : translation_unit) (ρ : region) (ty : type) (e : Expr)
        (K : list frame) : action :=
      match drop_qualifiers (type_of e), drop_qualifiers ty , glval_cat e with
      | Tnamed src , Tnamed target , Some vc =>
          Atau (Feval vc tu ρ e, KFdyncast_loc src target :: K)
      | _ , _ , _ => Aloop
      end.

    Definition plan_derived2base (tu : translation_unit) (ρ : region) (path : list type)
        (ty : type) (e : Expr) (K : list frame) : action :=
      match drop_qualifiers (type_of e), drop_qualifiers ty with
      | Tnamed derived , Tnamed base =>
          plan_glcast tu ρ ty (derived_to_base_ty (σ:=σ) derived (path ++ [Tnamed base])) e K
      | _ , _ => Aloop
      end.

    Definition plan_base2derived (tu : translation_unit) (ρ : region) (path : list type)
        (ty : type) (e : Expr) (K : list frame) : action :=
      match drop_qualifiers (type_of e), drop_qualifiers ty with
      | Tnamed base , Tnamed derived =>
          plan_glcast tu ρ ty (base_to_derived_ty (σ:=σ) derived (path ++ [Tnamed base])) e K
      | _ , _ => Aloop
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
      | Ederef e ty => Atau (Feval VCo tu ρ e, KFderef (erase_qualifiers ty) :: K)
      | Eassign l r ty =>
          (* A well-typed assignment stores a value of the type of the object. *)
          if bool_decide (erase_qualifiers (type_of r) = erase_qualifiers ty) then
            plan2 (evaluation_order.order_of (language_version tu) OOEqual)
              (Feval VCl tu ρ l) (Feval VCo tu ρ r) (Oassign (erase_qualifiers ty)) K
          else Aloop
      | Eassign_op o l r ty => plan_assign_op tu ρ o l r ty K
      | Epreinc e ty => plan_incdec tu ρ Badd e true K
      | Epredec e ty => plan_incdec tu ρ Bsub e true K
      | Ecomma e1 e2 => Atau (Fdiscard tu ρ e1, KFcomma VCl tu ρ e2 :: K)
      | Eif tst th el _ =>
          Atau (Feval VCo tu ρ tst, KFcond VCl (type_of tst) tu ρ th el :: K)
      | Eif2 n common tst th el ty => plan_cond2 VCl tu ρ n common tst th el ty K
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
      | Ecast (Cderived2base path (Tref ty)) e => plan_derived2base tu ρ path ty e K
      | Ecast (Cbase2derived path (Tref ty)) e => plan_base2derived tu ρ path ty e K
      | Ecast (Cdynamic (Tref ty)) e => plan_dyncast_ref tu ρ ty e K
      | Ecall f es => plan_ecall VCl tu ρ f es (type_of (Ecall f es)) K
      | Esubscript e i t => plan_esubscript false tu ρ e i t K
      | Emember arrow a m _ ty => plan_emember false tu ρ arrow a m ty K
      | Emember_ignore arrow obj e => plan_ignore VCl tu ρ arrow obj e K
      | Emember_call arrow (inl (fn, Direct, fty)) obj es =>
          plan_emcall VCl tu ρ arrow fn fty obj es (type_of e) K
      | Emember_call arrow (inl (fn, ct, fty)) obj es =>
          plan_emcall_vs VCl tu ρ arrow ct fn fty obj es (type_of e) K
      | Eoperator_call oo oi es => plan_opcall VCl tu ρ oo oi es (type_of e) K
      | Ematerialize_temp e Lvalue => plan_temp tu ρ e K
      (* This follows [wp_lval_explicit_cast]. *)
      | Eexplicit_cast _ _ e => Atau (Feval VCl tu ρ e, K)
      (* This follows [wp_lval_opaque_ref]. *)
      | Eopaque_ref n (Tref t) => Atau (Feval VCl tu ρ (Evar (localname.opaque n) t), K)
      (* This follows [wp_lval_typeid_type] and [wp_lval_typeid_expr]. *)
      | Etypeid (inl ty) t => if typeid_ok ty then Atau (Ftypeinfo ty t 1, K) else Aloop
      | Etypeid (inr e) t =>
          match drop_qualifiers (type_of e) , glval_cat e with
          | Tnamed cls , Some vc => Atau (Feval vc tu ρ e, KFtypeid cls t :: K)
          | _ , _ => Aloop
          end
      | _ => Aloop
      end.

    Definition plan_xval (tu : translation_unit) (ρ : region) (e : Expr)
        (K : list frame) : action :=
      match e with
      | Ecomma e1 e2 => Atau (Fdiscard tu ρ e1, KFcomma VCx tu ρ e2 :: K)
      | Eif tst th el _ =>
          Atau (Feval VCo tu ρ tst, KFcond VCx (type_of tst) tu ρ th el :: K)
      | Eif2 n common tst th el ty => plan_cond2 VCx tu ρ n common tst th el ty K
      | Eimplicit e => Atau (Feval VCx tu ρ e, K)
      | Eandclean e => Atau (Feval VCx tu ρ e, KFclean tu :: K)
      | Ecast (Cnoop (Trv_ref _)) e =>
          match glval_cat e with
          | Some vc => Atau (Feval vc tu ρ e, K)
          | None => Aloop
          end
      | Ecast (Cderived2base path (Trv_ref ty)) e => plan_derived2base tu ρ path ty e K
      | Ecast (Cbase2derived path (Trv_ref ty)) e => plan_base2derived tu ρ path ty e K
      | Ecast (Cdynamic (Trv_ref ty)) e => plan_dyncast_ref tu ρ ty e K
      | Ecall f es => plan_ecall VCx tu ρ f es (type_of (Ecall f es)) K
      | Esubscript e i t => plan_esubscript true tu ρ e i t K
      | Emember arrow a m _ ty => plan_emember true tu ρ arrow a m ty K
      (* [wp_xval_member_ignore] evaluates [e] as an lvalue. *)
      | Emember_ignore arrow obj e => plan_ignore VCl tu ρ arrow obj e K
      | Emember_call arrow (inl (fn, Direct, fty)) obj es =>
          plan_emcall VCx tu ρ arrow fn fty obj es (type_of e) K
      | Emember_call arrow (inl (fn, ct, fty)) obj es =>
          plan_emcall_vs VCx tu ρ arrow ct fn fty obj es (type_of e) K
      | Eoperator_call oo oi es => plan_opcall VCx tu ρ oo oi es (type_of e) K
      | Ematerialize_temp e Xvalue => plan_temp tu ρ e K
      (* This follows [wp_xval_explicit_cast]. *)
      | Eexplicit_cast _ _ e => Atau (Feval VCx tu ρ e, K)
      (* This follows [wp_xval_opaque_ref]. *)
      | Eopaque_ref n (Trv_ref t) => Atau (Feval VCl tu ρ (Evar (localname.opaque n) t), K)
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

    (** This follows [wp_initialize], for scalar objects and for the arrays
        of [array_scalar] ([wp_init]). *)
    Definition plan_initialize (tu : translation_unit) (ρ : region) (qty : type)
        (p : ptr) (e : Expr) (K : list frame) : action :=
      match scalar_type qty with
      | Some (ty, c) =>
          (* A well-typed initializer has the type of the object. *)
          if bool_decide (erase_qualifiers (type_of e) = ty) then
            Atau (Feval VCo tu ρ e, KFinit_store ty c p :: K)
          else Aloop
      | None =>
          match array_scalar qty with
          | Some _ => Atau (Finit tu ρ qty p e, K)
          | None =>
              (* A class type: [wp_init]. *)
              match decompose_type qty with
              | (cv, Tnamed _) => if q_volatile cv then Aloop else Atau (Finit tu ρ qty p e, K)
              | _ => Aloop
              end
          end
      end.

    (** This follows [wp_init_initlist_array] and
        [wp_init_implicit_init_array], for arrays of scalars. The dynamic type
        [ty] gives the size ([erase_qualifiers] respects [≡]). The type of
        the initializer gives the element type ([is_array_of]). The machine
        first takes the elements from the arrays that it keeps
        ([Aclaim_array]). *)
    Definition plan_init (tu : translation_unit) (ρ : region) (ty : type) (p : ptr)
        (e : Expr) (K : list frame) : action :=
      match e with
      | Einitlist es fill aty =>
          match array_elem aty with
          | Some ety =>
              match erase_qualifiers ty with
              | Tarray ety0 sz =>
                  match scalar_type ety , initlist_exprs es fill sz with
                  | Some (ety1, _) , Some es' =>
                      if bool_decide (ety1 = ety0) then
                        Aclaim_array ety0 sz p (Finitlist tu ρ ety p es' 0 1, K)
                      else Aloop
                  | _ , _ => Aloop
                  end
              | _ => Aloop
              end
          | None =>
              (* This follows [wp_init_initlist_struct] for a non-<<const>>
                 object of a class of [struct_fields]: the machine gives the
                 storage ([Aclaim_obj]), which becomes the fields
                 ([Aopen_struct]), then initializes the fields in order
                 ([wp_each]). *)
              match fill , decompose_type ty with
              | None , (cv, Tnamed cls) =>
                  if q_const cv then Aloop else
                  match tu.(types) !! cls with
                  | Some (Gstruct st) =>
                      match struct_fields st with
                      | Some _ =>
                          if bool_decide (st.(s_bases) = nil) &&
                             negb (has_vtable st) &&
                             bool_decide (length es = length st.(s_bases) + length st.(s_fields))
                          then
                            Aclaim_obj (Tnamed cls) p
                              (Fopen cls p (Feach tu ρ
                                 ((fun '(m, e) => (p ,, _field (Field cls m.(mem_name)), m.(mem_type), e))
                                    <$> combine st.(s_fields) (skipn (length st.(s_bases)) es))
                                 FreeTemps.id), K)
                          else Aloop
                      | None => Aloop
                      end
                  | _ => Aloop
                  end
              | _ , _ => Aloop
              end
          end
      | Eimplicit_init aty =>
          (* The elements of pointer type are not supported: BRiCk does not
             give [has_type] for the null pointer at each pointer type. *)
          match array_elem aty with
          | Some ety =>
              match erase_qualifiers ty with
              | Tarray ety0 sz =>
                  match scalar_type ety , get_default ety with
                  | Some (ety1, c) , Some v =>
                      if bool_decide (ety1 = ety0) && nonptr_prim_type ety1 then
                        Aassume (has_type_prop v ety1)
                          (Fclaim ety0 sz p (Ffill ety0 c p v (seqN 0 sz)), K)
                      else Aloop
                  | _ , _ => Aloop
                  end
              | _ => Aloop
              end
          | None => Aloop
          end
      (* This follows [wp_init_constructor] for a non-<<const>> object of
         class type: the machine first gives the storage, which it keeps, to
         the program ([Aclaim_obj]), then evaluates the arguments in the
         order [nd] and calls the constructor ([CallCFin]). The machine
         supports constructors of definite arity with the parameters of
         [param_ok_in] (scalar types, reference types, some class types).
         The machine loops on a class with virtual bases ([Gvstruct]): it
         does not construct virtual bases ([wp_init_complete_vstruct]). *)
      | Econstructor cnd es _ =>
          match decompose_type ty with
          | (cv, Tnamed cls) =>
              if q_const cv then Aloop else
              if is_vstruct σ cls then Aloop else
              match tu.(symbols) !! cnd with
              | Some (Oconstructor c) =>
                  let fty := type_of_value (Oconstructor c) in
                  match marg_types fty with
                  | Some (ts, Ar_Definite) =>
                      if bool_decide (length ts = length es) && forallb (param_ok_in tu) ts
                      then
                        Aclaim_obj (Tnamed cls) p
                          (Fargs evaluation_order.nd tu ρ
                             (map (fun '(t, e) => CIarg t e) (combine ts es)) nil
                             (CallCFin fty (_global cnd) p ts), K)
                      else Aloop
                  | _ => Aloop
                  end
              | _ => Aloop
              end
          | _ => Aloop
          end
      (* This follows [wp_init_clean]. *)
      | Eandclean e => Atau (Finit tu ρ ty p e, KFinit_clean tu :: K)
      (* This follows [wp_init_member_call] and [wp_init_operator_call]: as
         for [Ecall] ([Acheck_obj]), then [plan_imcall]. *)
      | Emember_call _ _ _ _ | Eoperator_call _ _ _ =>
          match decompose_type ty with
          | (cv, Tnamed cls) =>
              if q_const cv then Aloop
              else Acheck_obj (Tnamed cls) p (Ficall tu ρ p e, K)
          | _ => Aloop
          end
      (* This follows [wp_init_call] for an object of class type: the machine
         checks that it keeps the storage at [p] ([Acheck_obj]), then
         evaluates the items as [plan_ecall]. The callee constructs its
         result at [p] ([ret_slot]). A <<const>> object is a loop:
         [wp_init_call], [wp_init_member_call] and [wp_init_operator_call] do
         not make the object <<const>> ([wp_init_constructor] does, with
         [wp_make_const]), thus a later store to the object has a proof. *)
      | Ecall f es =>
          match decompose_type ty , plan_icall tu ρ f es p with
          | (cv, Tnamed cls) , Some fc =>
              if q_const cv then Aloop else Acheck_obj (Tnamed cls) p (fc, K)
          | _ , _ => Aloop
          end
      (* This follows [wp_init_comma], [wp_init_condition] and
         [wp_init_explicit_cast]: the initialization of the object at [p]
         is the initialization by a subexpression. *)
      | Ecomma e1 e2 => Atau (Fdiscard tu ρ e1, KFinit_comma tu ρ ty p e2 :: K)
      | Eif tst th el _ =>
          Atau (Feval VCo tu ρ tst, KFinit_cond (type_of tst) tu ρ ty p th el :: K)
      | Eexplicit_cast _ _ e => Atau (Finit tu ρ ty p e, K)
      | _ => Aloop
      end.

    (** This follows [wp_init_member_call] and [wp_init_operator_call]: the
        call as [plan_emcall], [plan_emcall_vs] and [plan_opcall], with an end
        of the call that initializes the object at [p] ([KFinit_ret]). *)
    Definition plan_imcall (tu : translation_unit) (ρ : region) (p : ptr) (e : Expr)
        (K : list frame) : action :=
      match e with
      | Emember_call arrow (inl (fn, ct, fty0)) obj es =>
          match arrow_aggregate_type arrow (decltype_of_expr obj) with
          | Some (_, cv, nm) =>
              let eo := evaluation_order.order_of (language_version tu) OOCall in
              let fty := normalize_type fty0 in
              match ct with
              | Direct =>
                  plan_mcall_fin tu ρ eo arrow obj fty es
                    (CallMIFin (Tmember_func (tqualified cv (Tnamed nm)) fty)
                       (_global (resolve:=σ) fn) p) K
              | Virtual =>
                  match receiver_shape_of Virtual obj, decompose_type (tqualified cv (Tnamed nm)) with
                  | RPlain, (tq, Tnamed cls) =>
                      plan_mcall_fin tu ρ eo arrow obj fty es (CallVIFin tq cls fn fty p) K
                  | _, _ => Aloop
                  end
              | Static =>
                  plan_mcall_fin tu ρ eo arrow obj fty es
                    (CallSIFin fty (_global (resolve:=σ) fn) p) K
              end
          | None => Aloop
          end
      | Eoperator_call oo oi es =>
          let eo := evaluation_order.order_of (language_version tu) oo in
          match oi with
          | operator_impl.Func fn fty0 =>
              let fty := normalize_type fty0 in
              match as_function fty with
              | Some ft =>
                  match ft.(ft_arity) with
                  | Ar_Definite =>
                      if bool_decide (length ft.(ft_params) = length es) &&
                         negb (bool_decide (es = nil)) &&
                         forallb (param_ok_in tu) ft.(ft_params)
                      then
                        Atau (Fargs eo tu ρ (map (fun '(t, e) => CIarg t e) (combine ft.(ft_params) es))
                                nil (CallGIFin fty (_global (resolve:=σ) fn) p ft.(ft_params)), K)
                      else Aloop
                  | Ar_Variadic => Aloop
                  end
              | None => Aloop
              end
          | operator_impl.MFunc fn Direct fty0 =>
              match es with
              | eobj :: es =>
                  plan_mcall_fin tu ρ eo false eobj (normalize_type fty0) es
                    (CallMIFin (Tmember_func (type_of eobj) (normalize_type fty0))
                       (_global (resolve:=σ) fn) p) K
              | nil => Aloop
              end
          | operator_impl.MFunc fn Virtual fty0 =>
              match es with
              | eobj :: es =>
                  match receiver_shape_of Virtual eobj, decompose_type (type_of eobj) with
                  | RPlain, (tq, Tnamed cls) =>
                      plan_mcall_fin tu ρ eo false eobj (normalize_type fty0) es
                        (CallVIFin tq cls fn (normalize_type fty0) p) K
                  | _, _ => Aloop
                  end
              | nil => Aloop
              end
          | operator_impl.MFunc _ Static _ => Aloop
          end
      | _ => Aloop
      end.

    (** This follows [wp_array_init]. *)
    Definition plan_initlist (tu : translation_unit) (ρ : region) (ety : type) (p : ptr)
        (es : list Expr) (idx : Z) (free : FreeTemps.t) (K : list frame) : action :=
      match es with
      | nil => Atau (Fret (Rtemps free), K)
      | e :: es =>
          Atau (Finitialize tu ρ ety (p .[ erase_qualifiers ety ! idx ]) e,
                KFinitlist tu ρ ety p es idx free :: K)
      end.

    Definition plan_fill (ty : type) (c : bool) (p : ptr) (v : val) (ixs : list N)
        (K : list frame) : action :=
      match ixs with
      | nil => Atau (Fret (Rtemps 1), K)
      | i :: ixs => Astore ty c (p .[ ty ! Z.of_N i ]) v (Ffill ty c p v ixs, K)
      end.

    (** The destruction of the elements of an array, the last element first
        ([wp_destroy_array]). *)
    Definition arr_frees (ety : type) (sz : N) (p : ptr) : FreeTemps.t :=
      foldl (fun acc i =>
               FreeTemps.seq (FreeTemps.delete None ety (p .[ erase_qualifiers ety ! Z.of_N i ])) acc)
        FreeTemps.id (seqN 0 sz).

    (** This follows [destroy_val] for a non-<<const>> object of class type
        ([wp_destroy_named], [wp_destructor]): a step, then the call of the
        destructor, then the deallocation of the storage ([KFdtor_ret]). *)
    Definition plan_destroy (tu : translation_unit) (qty : type) (p : ptr)
        (K : list frame) : action :=
      match decompose_type qty with
      | (cv, Tnamed cls) =>
          if q_const cv then Aloop else
          match class_dtor tu cls with
          | Some dn => Atau (Fcall (dtor_type cls) (_global dn) [p], KFdtor_ret (Tnamed cls) p :: K)
          | None => Aloop
          end
      | _ => Aloop
      end.

    (** This follows [interp] and [destroy_val], for scalar objects, arrays
        of scalars and class objects only. *)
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
          | None =>
              match qty with
              | Tarray ety sz =>
                  if scalar_type ety is Some _ then Atau (Ffree tu (arr_frees ety sz p), K)
                  else Aloop
              (* A reference ([wp_destroy_val]): the machine frees its storage. *)
              | Tref t | Trv_ref t => Afree (Tref (erase_qualifiers t)) p (Fret Rdone, K)
              | _ => plan_destroy tu qty p K
              end
          end
      (* A by-value argument ([wp_arg], [KFargcls]): the logic can make the
         object mutable before its destruction, and the machine does not
         support this for a class type ([plan_const]). *)
      | FreeTemps.delete_arg _ _ => Aloop
      | FreeTemps.delete_va _ _ => Aloop
      | FreeTemps.release _ _ _ => Aloop
      end.

    (** This follows [wp_decl_var] for a reference ([ref_type]). A reference
        needs an initializer. *)
    Definition plan_decl_ref (tu : translation_unit) (ρ : region) (x : ident) (qty : type)
        (init : option Expr) (K : list frame) : action :=
      match ref_type qty , init with
      | Some (t, rv) , Some e =>
          Aalloc (Tref (erase_qualifiers t)) (fun p =>
            let ρ' := Rbind x p ρ in
            (Finitref tu ρ' t rv p e, KFdecl tu ρ' (FreeTemps.delete (Some x) qty p) :: K))
      | _ , _ => Aloop
      end.

    (** This follows [wp_decl_var] for an object of class type: the machine
        allocates and keeps the storage, then runs [wp_init]. Class objects
        need an initializer ([default_initialize] is [False] for them). *)
    Definition plan_decl_class (tu : translation_unit) (ρ : region) (x : ident) (qty : type)
        (cls : globname) (init : option Expr) (K : list frame) : action :=
      match init with
      | Some e =>
          Aalloc_obj (Tnamed cls) (fun p =>
            let ρ' := Rbind x p ρ in
            (Finit tu ρ' qty p e, KFdecl tu ρ' (FreeTemps.delete (Some x) qty p) :: K))
      | None => Aloop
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
          | None =>
              (* An array of scalars ([array_scalar]). Without an
                 initializer, the elements stay uninitialized
                 ([default_initialize_array]); <<const>> elements need an
                 initializer. *)
              match array_scalar qty with
              | Some (ety, c, sz) =>
                  match init with
                  | Some e =>
                      Aalloc_array ety sz (fun p =>
                        let ρ' := Rbind x p ρ in
                        (Finitialize tu ρ' qty p e,
                         KFdecl tu ρ' (FreeTemps.delete (Some x) qty p) :: K))
                  | None =>
                      if c then Aloop
                      else Aalloc_array ety sz (fun p =>
                        (Fclaim ety sz p
                           (Fret (Renv (Rbind x p ρ) (FreeTemps.delete (Some x) qty p))), K))
                  end
              | None =>
                  match decompose_type qty with
                  | (_, Tnamed cls) => plan_decl_class tu ρ x qty cls init K
                  | _ => plan_decl_ref tu ρ x qty init K
                  end
              end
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
          | None => plan_return_other tu ρ rty e K
          end
      | Sbreak => Atau (Fret (Rstmt Break), K)
      | Scontinue => Atau (Fret (Rstmt Continue), K)
      (* A label has no effect when the statement is reached in sequence
         ([wp_labeled]). The machine does not support <<goto>>. *)
      | Slabeled _ s => Atau (Fexec tu ρ s, K)
      (* This follows [wp_case] and [wp_default]. A <<case>> or <<default>>
         label has no effect when it is reached in sequence. *)
      | Scase _ | Sdefault => Atau (Fret (Rstmt Normal), K)
      (* This follows [wp_switch]. The entries of the body are those of
         [wp_switch_block]. The machine loops on a body that
         [wp_switch_block] rejects (a <<case>> label in a nested statement
         or after a declaration, two <<default>> labels) and on a body that
         is not a block. *)
      | Sswitch init decl e (Sseq b) =>
          match pre_stmt init decl with
          | Some ss => Atau (Fexec tu ρ (Sseq (ss ++ [Sswitch None None e (Sseq b)])), K)
          | None =>
              match wp_switch_block (Some (default_from_cases (get_cases b))) b with
              | Some cases => Atau (Feval VCo tu ρ e, KFswitch (type_of e) tu ρ cases :: K)
              | None => Aloop
              end
          end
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

    (** The address of the array element: the base [rb], the index [ri]
        ([wp_lval_subscript]). An address that is not a valid reference to an
        object of type [t] is undefined behavior (no step), also without an
        access. *)
    Definition plan_subscript (ity t : type) (rb ri : res) (free : FreeTemps.t)
        (K : list frame) : action :=
      match res_ptr rb , ri with
      | Some p , Rval w _ =>
          Amem (fun m c' => exists z,
            val_related (σ:=σ) ity (Vint z) w /\
            mem_ref σ m t (p .[ erase_qualifiers t ! z ]) /\
            c' = (Fret (Rloc (p .[ erase_qualifiers t ! z ]) free), K))
      | _ , _ => Astuck
      end.

    (** The location of the member [m] of type [ty] of the object of class
        [nm] at [p] ([read_decl]). For a member of reference type, the
        machine loads the reference. For other members, an address that is
        not a valid reference to an object of type [ty] is undefined
        behavior (no step). *)
    Definition plan_member (nm : name) (m : atomic_name) (ty : type) (p : ptr)
        (free : FreeTemps.t) (K : list frame) : action :=
      let pf := p ,, _field (Field nm m) in
      match drop_qualifiers ty with
      | Tref rty | Trv_ref rty =>
          Aload (Tref (erase_qualifiers rty)) pf (fun w =>
            match w with
            | Vptr r => (Fret (Rloc r free), K)
            | _ => (Floop, K)
            end)
      | _ =>
          Amem (fun mm c' => mem_ref σ mm (erase_qualifiers ty) pf /\
                             c' = (Fret (Rloc pf free), K))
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
      | Oassign_op tu o sty from tl tr resT to , Rloc p _ , Rval w2 _ =>
          (* The read of an indeterminate value is undefined behavior. *)
          Aload sty p (fun w1 =>
            if init_checked sty && bool_decide (w1 = Vundef) then (Fstuck, K)
            else (Fret (Rval w1 1),
                  KFarith tu o from tl tr resT to w2 :: KFstore sty p (Rloc p free) :: K))
      | Oassign_ptr tu o sty t1 t2 , Rloc p _ , Rval w2 _ =>
          (* The read of an indeterminate value is undefined behavior. *)
          Aload sty p (fun w1 =>
            if init_checked sty && bool_decide (w1 = Vundef) then (Fstuck, K)
            else (Fret (Rval w1 1),
                  KFbinop1 tu o t1 t2 t1 w2 :: KFstore sty p (Rloc p free) :: K))
      | Obf_assign ty , Rbf p None _ , Rval w _ =>
          match scalar_type ty with
          | Some (ty, _) => Astore ty false p w (Fret (Rbf p None free), K)
          | None => Aloop
          end
      | Obf_assign ty , Rbf p (Some d) _ , Rval w _ =>
          Atau (Fret (Rval w 1), KFbf_store p d (Rbf p (Some d) free) :: K)
      | Osubscript true ity t , rb , ri => plan_subscript ity t rb ri free K
      | Osubscript false ity t , ri , rb => plan_subscript ity t rb ri free K
      | _ , _ , _ => Aloop
      end.

    (** The delivery of the result [r] to the frame [fr]. *)
    Definition plan_ret (r : res) (fr : frame) (K : list frame) : action :=
      match fr , r with
      | KFbf_field None d , Rloc p free => Atau (Fret (Rbf p (Some d) free), K)
      | KFbf_field (Some t) d , Rval (Vptr p) free =>
          (* The object pointer must be a valid reference ([read_arrow]). *)
          Amem (fun m c' => mem_ref σ m t p /\ c' = (Fret (Rbf p (Some d) free), K))
      | KFbf_glvalue , Rloc p free => Atau (Fret (Rbf p None free), K)
      | KFbf_comma tu ρ e2 , Rtemps free1 =>
          Atau (Fbf tu ρ e2, KFaddfree free1 :: K)
      | KFbf_cond ty tu ρ th el , Rval w free =>
          truth σ ty w (fun b =>
            (Fbf tu ρ (if b then th else el), KFaddfree free :: K))
      | KFaddfree free1 , Rbf p od free2 => Atau (Fret (Rbf p od (free2 >*> free1)), K)
      | KFclean tu , Rbf p od free => Atau (Ffree tu free, KFret (Rbf p od 1) :: K)
      | KFbf_l2r ty , Rbf p None free => Atau (Fret (Rloc p free), KFl2r ty :: K)
      | KFbf_l2r ty , Rbf p (Some d) free =>
          (* The read of an indeterminate bit-field is undefined behavior
             (no step). *)
          if bf_ok σ d && bitfield_expr.info_ok (genv_abi σ) d.(bfd_info) ty then
            Amem (fun m c' => exists z,
              mem_bf_load σ m p d.(bfd_cls) d.(bfd_info).(bf_run) d.(bfd_field) z /\
              c' = (Fret (Rval (Vint z) free), K))
          else Aloop
      | KFbf_store p d r , Rval (Vint z) _ =>
          (* The stored value is reduced to the width of the bit-field. *)
          if bf_ok σ d then
            Abf_store p d.(bfd_cls) d.(bfd_info).(bf_run) d.(bfd_field)
              (bitfield.trunc d.(bfd_info).(bf_signed) d.(bfd_info).(bf_width) z) (Fret r, K)
          else Aloop
      (* A raw byte ([Vraw]) that represents an integer is not supported. *)
      | KFbf_store _ _ _ , Rval _ _ => Aloop
      | KFl2r ty , Rloc p free =>
          (* The lvalue-to-rvalue conversion of an indeterminate value is
             undefined behavior. *)
          Aload ty p (fun w =>
            if init_checked ty && bool_decide (w = Vundef) then (Fstuck, K)
            else (Fret (Rval w free), K))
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
      (* [expr.unary.op]/1: the indirection through a pointer that does not
         point to an object is undefined behavior (no step), also without
         an access. *)
      | KFderef ty , Rval (Vptr p) free =>
          Amem (fun m c' => mem_ref σ m ty p /\ c' = (Fret (Rloc p free), K))
      | KFcond vc ty tu ρ th el , Rval w free =>
          truth σ ty w (fun b =>
            (Feval vc tu ρ (if b then th else el), KFaddfree free :: K))
      | KFcond2 vc tu ρ tst th el ty p , Rtemps free1 =>
          Atau (Feval VCo tu ρ tst, KFcond2_br vc (type_of tst) tu ρ th el ty p free1 :: K)
      | KFcond2_br vc tty tu ρ th el ty p free1 , Rval w free2 =>
          truth σ tty w (fun b =>
            (Feval vc tu ρ (if b then th else el),
             KFaddfree (free2 >*> FreeTemps.delete None ty p >*> free1)%free :: K))
      | KFclean tu , Rval v free => Atau (Ffree tu free, KFret (Rval v 1) :: K)
      | KFclean tu , Rloc p free => Atau (Ffree tu free, KFret (Rloc p 1) :: K)
      | KFinit_clean tu , Rtemps free => Atau (Ffree tu free, KFret (Rtemps 1) :: K)
      | KFinit_comma tu ρ ty p e2 , Rtemps free1 =>
          Atau (Finit tu ρ ty p e2, KFinit_addfree free1 :: K)
      | KFinit_cond tty tu ρ ty p th el , Rval w free =>
          truth σ tty w (fun b =>
            (Finit tu ρ ty p (if b then th else el), KFinit_addfree free :: K))
      | KFinit_addfree free1 , Rtemps free2 => Atau (Fret (Rtemps (free2 >*> free1)), K)
      | KFatom_arg tu ρ ao ty pending acc n , Rval w free =>
          Atau (Fatom_args tu ρ ao ty pending ((n, w, free) :: acc), K)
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
      | KFoffset off , Rval (Vptr p) free =>
          Atau (Fret (Rval (Vptr (if bool_decide (p = nullptr) then nullptr else p ,, off)) free), K)
      | KFoffset_loc ty off , Rloc p free =>
          Amem (fun m c' => mem_ref σ m ty (p ,, off) /\ c' = (Fret (Rloc (p ,, off) free), K))
      (* A null pointer stays null ([expr.dynamic.cast]/6). Else the machine
         reads the dynamic type as [with_mdc] does. No derivation is undefined
         behavior (no step), as for a virtual call ([plan_vcall]). A failed
         cast gives the null pointer. An undetermined result loops. *)
      | KFdyncast src ot , Rval (Vptr p) free =>
          if bool_decide (p = nullptr) then Atau (Fret (Rval (Vptr nullptr) free), K)
          else Amem (fun m c' => exists mdc,
            mdc <> nil /\ mem_derivation σ m p src mdc /\
            c' = match dyncast_res mdc ot with
                 | Some (Some off) => (Fret (Rval (Vptr (p ,, off)) free), K)
                 | Some None => (Fret (Rval (Vptr nullptr) free), K)
                 | None => (Floop, K)
                 end)
      (* A failed cast to a reference throws <<std::bad_cast>>
         ([expr.dynamic.cast]/10). The machine has no exceptions: it loops. *)
      | KFdyncast_loc src target , Rloc p free =>
          Amem (fun m c' => exists mdc,
            mdc <> nil /\ mem_derivation σ m p src mdc /\
            c' = match dyncast_res mdc (Some target) with
                 | Some (Some off) => (Fret (Rloc (p ,, off) free), K)
                 | _ => (Floop, K)
                 end)
      (* This follows [wp_lval_typeid_expr]: no derivation is undefined
         behavior (no step), as for a virtual call. *)
      | KFtypeid cls t , Rloc p free =>
          Amem (fun m c' => exists mdc,
            mdc <> nil /\ mem_derivation σ m p cls mdc /\
            c' = match mdc with
                 | most_derived :: _ =>
                     if typeid_ok (Tnamed most_derived)
                     then (Ftypeinfo (Tnamed most_derived) t free, K)
                     else (Floop, K)
                 | nil => (Floop, K)
                 end)
      | KFinit_store ty c p , Rval w free =>
          Astore ty c p w (Fret (Rtemps free), K)
      (* This follows [wp_operand_new]: a null pointer is not supported
         (the machine loops); else the object, then its initialization.
         Without an initializer, the default initialization of a scalar has
         no effect. *)
      | KFnew tu ρ aty oinit , Rval (Vptr ps) free =>
          if bool_decide (ps = nullptr) then Aloop else
          Anew aty ps (fun pobj =>
            match oinit with
            | Some e => (Finitialize tu ρ aty pobj e, KFnew_ret pobj free :: K)
            | None => (Fret (Rtemps FreeTemps.id), KFnew_ret pobj free :: K)
            end)
      | KFnew_ret pobj free , Rtemps free' =>
          Atau (Fret (Rval (Vptr pobj) (free' >*> free)), K)
      (* The binding of a reference to an invalid location is undefined
         behavior (no step). *)
      | KFinit_ref ty p , Rloc p' free =>
          Amem (fun m c' => mem_ref σ m ty p' /\
                            c' = (Fret (Rval (Vptr p') free), KFinit_store (Tref ty) false p :: K))
      | KFtemp ty p , Rtemps free =>
          Atau (Fret (Rloc p (FreeTemps.delete None ty p >*> free)), K)
      | KFinitlist tu ρ ety p es idx free , Rtemps free' =>
          Atau (Finitlist tu ρ ety p es (Z.succ idx) (free' >*> free), K)
      | KFincdec tu o sty t ity pre , Rloc p free =>
          (* The read of an indeterminate value is undefined behavior. *)
          Aload sty p (fun w =>
            if init_checked sty && bool_decide (w = Vundef) then (Fstuck, K)
            else (Fret (Rval w 1),
                  KFarith tu o t ity ity ity t (Vint 1) ::
                  KFstore sty p (if pre then Rloc p free else Rval w free) :: K))
      | KFarith tu o from tl tr resT to w2 , Rval w1 _ =>
          Amem (fun m c' => exists w',
            m_arith σ m tu o from tl tr resT to w1 w2 w' /\ c' = (Fret (Rval w' 1), K))
      | KFstore ty p r , Rval w _ => Astore ty false p w (Fret r, K)
      | KFincdec_ptr tu o sty pre , Rloc p free =>
          (* The read of an indeterminate value is undefined behavior. *)
          Aload sty p (fun w =>
            if init_checked sty && bool_decide (w = Vundef) then (Fstuck, K)
            else (Fret (Rval w 1),
                  KFbinop1 tu o sty Tint sty (Vint 1) ::
                  KFstore sty p (if pre then Rloc p free else Rval w free) :: K))
      | KFbinop1 tu o t1 t2 t w2 , Rval w1 _ =>
          Amem (fun m c' => exists w',
            m_binop σ m tu o t1 t2 t w1 w2 w' /\ c' = (Fret (Rval w' 1), K))
      | KFmember nm m ty , Rloc p free | KFmember nm m ty , Rval (Vptr p) free =>
          plan_member nm m ty p free K
      | KFignore None vc tu ρ e , Rloc _ free1 =>
          Atau (Feval vc tu ρ e, KFaddfree free1 :: K)
      | KFignore (Some t) vc tu ρ e , Rval (Vptr p) free1 =>
          (* The object pointer must be a valid reference ([read_arrow]). *)
          Amem (fun m c' => mem_ref σ m t p /\ c' = (Feval vc tu ρ e, KFaddfree free1 :: K))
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
      (* The selection of the entry of a <<switch>> ([wp_switch]): the
         machine value [w] represents the integer [z], and the entry is
         enabled for [z]. If more than one entry is enabled, the choice is
         nondeterministic. *)
      | KFswitch ty tu ρ cases , Rval w free =>
          Atau (Ffree tu free, KFswitch_sel ty tu ρ cases w :: K)
      | KFswitch_sel ty tu ρ cases w , Rdone =>
          Apure (fun c' => exists z x,
            val_related (σ:=σ) ty (Vint z) w /\ x ∈ cases /\ x.1 z /\
            c' = (Fblock tu ρ x.2, KFswitch_body :: K))
      | KFswitch_body , Rstmt rt =>
          match rt with
          | Break => Atau (Fret (Rstmt Normal), K)
          | _ => Atau (Fret (Rstmt rt), K)
          end
      | KFfor_decl tu test incr body , Renv ρ free =>
          Atau (Fexec tu ρ (for_body test body), KFfor tu ρ incr :: KFscope tu free :: K)
      (* This follows [Kcleanup]. *)
      | KFcall ret consts , Rstmt rt => Atau (Fmutables consts, KFcallee ret rt :: K)
      | KFcallee ret rt , Rdone =>
          match rt with
          | ReturnVal p => Atau (Fret (Robj p), K)
          | Normal | ReturnVoid =>
              (* This follows [Kreturn]: the result of a function that
                 returns <<void>> is a new object of type <<void>>. *)
              match drop_qualifiers ret with
              | Tvoid =>
                  if q_const (take_qualifiers ret) then Aloop
                  else Aalloc Tvoid (fun p => (Fret Rdone, KFcallee ret (ReturnVal p) :: K))
              | _ => Astuck
              end
          | _ => Astuck
          end
      | KFbind ts args ρ consts body ret , Rdone =>
          Atau (Fbind ts args ρ consts body ret, K)
      | KFmutables consts , Rdone => Atau (Fmutables consts, K)
      (* Function calls: the caller side. *)
      | KFfunptr , Rval (Vptr fp) free => Atau (Fret (Rloc fp free), K)
      | KFargobj p , Rtemps free => Atau (Fret (Rloc p free), K)
      | KFargcls ty p , Rtemps free =>
          Atau (Fret (Rloc p (FreeTemps.delete_arg ty p >*> free)), K)
      | KFargs eo tu ρ pending acc n fin , Rloc p free =>
          Atau (Fargs eo tu ρ pending ((n, p, free) :: acc) fin, K)
      | KFcall_ret tu vc rty ifree free , Robj r =>
          Atau (Ffree tu ifree, KFret (Robj r) :: KFrecv vc rty free :: K)
      (* This follows [init_receive]: the result object is the object at
         [p]. The callee constructs the result at [p] ([ret_slot]), thus
         the check always holds. *)
      | KFinit_ret tu p ifree free , Robj r =>
          if bool_decide (r = p) then Atau (Ffree tu ifree, KFret (Rtemps free) :: K)
          else Aloop
      | KFrecv vc rty free , Robj r =>
          match vc with
          | VCo =>
              (* This follows [operand_receive]. *)
              Aload (erase_qualifiers rty) r (fun w =>
                (Fret Rdone, KFfree_ret (erase_qualifiers rty) r (Rval w free) :: K))
          | VCl | VCx =>
              (* This follows [lval_receive] and [xval_receive]. *)
              Aload (Tref (erase_qualifiers rty)) r (fun w =>
                match w with
                | Vptr p => (Fret Rdone, KFfree_ret (Tref (erase_qualifiers rty)) r (Rloc p free) :: K)
                | _ => (Floop, K)
                end)
          end
      | KFfree_ret ty p r , Rdone => Afree ty p (Fret r, K)
      (* The call of a method through a pointer that is not a valid
         reference to an object of the class is undefined behavior (no
         step). *)
      | KFthis ty , Rloc p free | KFthis ty , Rval (Vptr p) free =>
          Amem (fun m c' => mem_ref σ m ty p /\ c' = (Fret (Rloc p free), K))
      (* Constructors and destructors. *)
      | KFcbind ts args ρ consts cls p items body , Rdone =>
          Atau (Fcbind ts args ρ consts cls p items body, K)
      | KFinits tu ρ cls p items , Rtemps free =>
          Atau (Ffree tu free, KFthen (Finits tu ρ cls p items) :: K)
      | KFeach tu ρ items free , Rtemps free' =>
          Atau (Feach tu ρ items (free' >*> free), K)
      (* This follows [Kreturn_void]: the end of the object, then a new
         object of type <<void>> is the result ([KFcallee]). *)
      | KFdtor cls p , Rstmt rt =>
          match rt with
          | Normal | ReturnVoid =>
              (* The destruction of the fields, the last field first
                 ([wpd_members]), then [Aclose_struct]. *)
              match (genv_tu σ).(types) !! cls with
              | Some (Gstruct st) =>
                  match struct_fields st with
                  | Some flds =>
                      Atau (Fdmembers cls p (dtor_items σ cls st flds), KFcallee Tvoid Normal :: K)
                  | None => Aloop
                  end
              | _ => Aloop
              end
          | _ => Astuck
          end
      | KFdtor_ret ty p , Robj r => Afree_obj ty p (Fret Rdone, KFfree_ret Tvoid r Rdone :: K)
      | KFdmember cls p flds , Robj r => Afree Tvoid r (Fdmembers cls p flds, K)
      (* A result of the wrong kind for the frame: no step. *)
      | _ , _ => Astuck
      end.

    (** *** Function calls

        This follows [wp_func] ([logic/func.v]). The body of the function
        runs in the translation unit of the program ([genv_tu σ]). *)

    (** This follows [bind_vars], without the variadic functions. *)
    (** The binding of the parameters ([bind_vars] in [logic/func.v]). A
        <<const>> parameter becomes constant. The list [consts] has the
        <<const>> parameters in the reverse order. *)
    Definition plan_bind (ts : list (ident * decltype)) (args : list ptr) (ρ : region)
        (consts : list (ptr * decltype)) (body : Stmt) (ret : type)
        (K : list frame) : action :=
      match ts , args with
      | nil , nil => Atau (Fexec (genv_tu σ) ρ body, KFcall ret consts :: K)
      | xty :: ts , p :: args =>
          let qty := decompose_type xty.2 in
          if q_const qty.1 then
            Atau (Fconst (cQp.mut 1) (cQp.const 1) p qty.2,
                  KFbind ts args (Rbind xty.1 p ρ) ((p, qty.2) :: consts) body ret :: K)
          else Atau (Fbind ts args (Rbind xty.1 p ρ) consts body ret, K)
      | _ , _ => Aloop
      end.

    (** [plan_bind] for a constructor: after the parameters, the members are
        initialized ([wp_struct_initializer_list]), then the body runs in
        [Kcleanup] ([KFcall]). *)
    Definition plan_cbind (ts : list (ident * decltype)) (args : list ptr) (ρ : region)
        (consts : list (ptr * decltype)) (cls : globname) (p : ptr)
        (items : list init_item) (body : Stmt)
        (K : list frame) : action :=
      match ts , args with
      | nil , nil =>
          Atau (Finits (genv_tu σ) ρ cls p items,
                KFthen (Fexec (genv_tu σ) ρ body) :: KFcall Tvoid consts :: K)
      | xty :: ts , pa :: args =>
          let qty := decompose_type xty.2 in
          if q_const qty.1 then
            Atau (Fconst (cQp.mut 1) (cQp.const 1) pa qty.2,
                  KFcbind ts args (Rbind xty.1 pa ρ) ((pa, qty.2) :: consts) cls p items body :: K)
          else Atau (Fcbind ts args (Rbind xty.1 pa ρ) consts cls p items body, K)
      | _ , _ => Aloop
      end.

    (** The initialization of the bases ([wpi_bases]), the identity
        ([wp_init_identity]) and the members ([wpi_members]). A base: the
        initialization of the base subobject, then its temporaries
        ([KFinits]); [wp_unsettle_identity] needs no step (a ghost update).
        The identity: the step [IOinit]. A member without an initializer:
        its default initialization has no effect (a scalar), or the rule is
        [False] and the machine loops (a class; the machine keeps the
        storage of the field). *)
    Definition plan_inits (tu : translation_unit) (ρ : region) (cls : globname) (p : ptr)
        (items : list init_item) (K : list frame) : action :=
      match items with
      | nil => Atau (Fret Rdone, K)
      | IIbase b e :: items =>
          Atau (Finitialize tu ρ (Tnamed b) (p ,, _base cls b) e,
                KFinits tu ρ cls p items :: K)
      | IIident :: items => Aident IOinit cls p (Finits tu ρ cls p items, K)
      | IIfield ty _ None :: items =>
          match scalar_type ty with
          | Some _ => Atau (Finits tu ρ cls p items, K)
          | None => Aloop
          end
      | IIfield ty f (Some e) :: items =>
          Atau (Finitialize tu ρ ty (p ,, _field (Field cls f)) e,
                KFinits tu ρ cls p items :: K)
      end.

    (** The initialization of the objects [items] in order ([wp_each]). *)
    Definition plan_each (tu : translation_unit) (ρ : region) (items : list (ptr * type * Expr))
        (free : FreeTemps.t) (K : list frame) : action :=
      match items with
      | nil => Atau (Fret (Rtemps free), K)
      | (p, ty, e) :: items =>
          Atau (Finitialize tu ρ ty p e, KFeach tu ρ items free :: K)
      end.

    (** The items [flds] of the end of the object of class [cls] at [p]
        ([dtor_items]), then the end of the object ([Aclose_struct]). The
        destruction of a scalar field has no effect on the memory. A class
        field or a base: the call of its destructor ([wp_destroy_named],
        [wp_destructor]), then the deallocation of the result
        ([KFdmember]). An identity change: the step [Aident]. *)
    Definition plan_dmembers (cls : globname) (p : ptr) (flds : list dtor_item)
        (K : list frame) : action :=
      match flds with
      | nil => Aclose_struct cls p (Fret Rdone, K)
      | DIrevert :: flds => Aident IOrevert cls p (Fdmembers cls p flds, K)
      | DIsettle b :: flds => Aident IOsettle b (p ,, _base cls b) (Fdmembers cls p flds, K)
      | DIsub _ (FKscalar _) :: flds => Atau (Fdmembers cls p flds, K)
      | DIsub o (FKclass c) :: flds =>
          match class_dtor (genv_tu σ) c with
          | Some dn =>
              Atau (Fcall (dtor_type c) (_global dn) [p ,, o],
                    KFdmember cls p flds :: K)
          | None => Aloop
          end
      end.

    Definition plan_mutables (consts : list (ptr * decltype)) (K : list frame) : action :=
      match consts with
      | nil => Atau (Fret Rdone, K)
      | pty :: consts =>
          Atau (Fconst (cQp.const 1) (cQp.mut 1) pty.1 pty.2, KFmutables consts :: K)
      end.

    (** The configuration that enters the code [o] with the arguments [args].
        The machine supports only the functions with a body in C++, and the
        methods with a user-defined body. The first argument of a method is
        [this] ([wp_method]): the region of the body has it, and it is not a
        parameter. The machine loops on the compiler-provided and defaulted
        bodies of methods: a defaulted method can be compiler-provided in a
        larger unit ([OrDefault_le]), thus the two must agree. *)
    Definition enter_code (o : ObjValue) (args : list ptr) (K : list frame) : cfg :=
      match o with
      | Ofunction f =>
          match f.(f_body) , f.(f_arity) with
          | Some (Impl body) , Ar_Definite =>
              (Fbind f.(f_params) args (Remp None None f.(f_return)) nil body f.(f_return), K)
          | _ , _ => (Floop, K)
          end
      | Omethod m =>
          match m.(m_body) , m.(m_arity) , args with
          | Some (UserDefined body) , Ar_Definite , thisp :: args =>
              (Fbind m.(m_params) args (Remp (Some thisp) None m.(m_return)) nil body m.(m_return), K)
          | _ , _ , _ => (Floop, K)
          end
      (* A constructor of a class of [struct_fields] with a user-defined
         body and without delegation ([wp_ctor]): the storage becomes the
         fields ([Fopen]), then the parameters, the members and the body.
         Defaulted and compiler-provided bodies loop: a defaulted constructor
         can be compiler-provided in a larger unit ([OrDefault_le]). *)
      | Oconstructor c =>
          match c.(c_body) , c.(c_arity) , args , (genv_tu σ).(types) !! c.(c_class) with
          | Some (UserDefined ib) , Ar_Definite , thisp :: args , Some (Gstruct st) =>
              match struct_fields st , ctor_items ib.1 st ,
                    List.find (fun i => bool_decide (i.(init_path) = InitThis)) ib.1 with
              | Some _ , Some items , None =>
                  (Fopen c.(c_class) thisp
                     (Fcbind c.(c_params) args (Remp (Some thisp) None Tvoid) nil
                        c.(c_class) thisp items ib.2), K)
              | _ , _ , _ => (Floop, K)
              end
          | _ , _ , _ , _ => (Floop, K)
          end
      (* A destructor of a class of [struct_fields] ([wp_dtor]): the body,
         then the end of the object ([KFdtor]). A defaulted body has no
         statements. *)
      | Odestructor d =>
          match d.(d_body) , args , (genv_tu σ).(types) !! d.(d_class) with
          | Some b , [thisp] , Some (Gstruct st) =>
              match struct_fields st with
              | Some _ =>
                  let body := match b with
                              | UserDefined s | CompilerProvided s => s
                              | Defaulted => Sseq nil
                              end in
                  (Fexec (genv_tu σ) (Remp (Some thisp) None Tvoid) body,
                   KFdtor d.(d_class) thisp :: K)
              | None => (Floop, K)
              end
          | _ , _ , _ => (Floop, K)
          end
      | _ => (Floop, K)
      end.

    (** The call of the code at [fp] through a pointer of type [ft]. The call
        has no step if there is no code at [fp], or if the code has a
        different type. *)
    Definition plan_call (ft : type) (fp : ptr) (args : list ptr) (K : list frame) : action :=
      Apure (fun c' => exists o,
        mem_code σ fp o /\ ft = type_of_value o /\ c' = enter_code o args K).

    (** The virtual call ([dispatch Virtual], [resolve_virtual]): the
        machine reads the derivation of the object at [this] of the static
        class [cls] from the memory ([mem_derivation]), finds the final
        overrider of [fn] as BRiCk does ([get_impl]), adjusts [this] to the
        class [impl] of the overrider, and calls the overrider through the
        type of a method of [impl]. No step if the memory has no derivation
        for [this] (for example, an object whose construction is not
        complete, or not an object of class [cls]), or if the overrider is
        pure virtual or absent: this is undefined behavior. The machine loops
        on an overrider that only [vdispatch] finds (through virtual
        bases). *)
    Definition plan_vcall (tq : type_qualifiers) (cls : globname) (fn : obj_name)
        (fty : type) (this : ptr) (args : list ptr) (K : list frame) : action :=
      Amem (fun m c' => exists path,
        path <> nil /\ mem_derivation σ m this cls path /\
        match get_impl (σ:=σ) cls path fn with
        | Some (fa, impl, off) =>
            c' = (Fcall (Tmember_func (tqualified tq (Tnamed impl)) fty) fa
                    (_offset_ptr this off :: args), K)
        | None =>
            (* the machine does not model the dispatch through virtual
               bases ([vdispatch]): it loops *)
            match dispatch.vdispatch σ cls path fn with
            | Some _ => c' = (Floop, K)
            | None => False
            end
        end).

    (** The change of the constness of the object of type [ty] at [p]
        ([wp_const] in [logic/const.v]). The machine supports the scalar
        types, and only the change between two complete ownerships. *)
    Definition const_scalar (rty : type) : option type :=
      match rty with
      | Tptr _ | Tnum _ _ | Tchar_ _ | Tbool | Tnullptr | Tenum _
      | Tmember_pointer _ _ | Tfloat_ _ | Tvoid => Some (erase_qualifiers rty)
      | _ => None
      end.

    Definition plan_const (from to : cQp.t) (p : ptr) (ty : decltype)
        (K : list frame) : action :=
      let '(cv, rty) := decompose_type ty in
      if q_const cv then Atau (Fret Rdone, K)
      else if bool_decide (cQp.frac from = 1%Qp /\ cQp.frac to = 1%Qp) then
        match const_scalar rty with
        | Some ety =>
            Aretag ety (cQp.is_const from) (cQp.is_const to) p (Fret Rdone, K)
        | None => Aloop
        end
      else Aloop.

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
      | Fbf tu ρ e => plan_bf σ tu ρ e K
      | Finitialize tu ρ qty p e => plan_initialize tu ρ qty p e K
      | Finit tu ρ ty p e => plan_init tu ρ ty p e K
      | Finitlist tu ρ ety p es idx free => plan_initlist tu ρ ety p es idx free K
      | Ffill ty c p v ixs => plan_fill ty c p v ixs K
      | Fclaim ty n p f => Aclaim_array ty n p (f, K)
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
      | Fvcall tq cls fn fty this args => plan_vcall tq cls fn fty this args K
      | Fconst from to p ty => plan_const from to p ty K
      | Fbind ts args ρ consts body ret => plan_bind ts args ρ consts body ret K
      | Fmutables consts => plan_mutables consts K
      | Farg tu ρ it => plan_arg tu ρ it K
      | Fargs eo tu ρ pending acc fin => plan_args eo tu ρ pending acc fin K
      | Finitref tu ρ t rv p e => plan_initref tu ρ t rv p e K
      | Fopen cls p f => Aopen_struct cls p (f, K)
      | Fcbind ts args ρ consts cls p items body => plan_cbind ts args ρ consts cls p items body K
      | Finits tu ρ cls p items => plan_inits tu ρ cls p items K
      | Feach tu ρ items free => plan_each tu ρ items free K
      | Fdmembers cls p flds => plan_dmembers cls p flds K
      | Ficall tu ρ p e => plan_imcall tu ρ p e K
      | Fret r =>
          match K with
          | nil => Avalue
          | fr :: K => plan_ret r fr K
          end
      | Fatom_args tu ρ ao ty pending acc => plan_atom_args tu ρ ao ty pending acc K
      | Fatom ao ty ws free =>
          match atom_decode ao ty ws with
          | Some op =>
              (* An indeterminate result at a type of [init_checked] is
                 undefined behavior, as for a plain load ([KFl2r]). *)
              Aatom ty op (fun w =>
                if init_checked (atom_ret_type ao ty) && bool_decide (w = Vundef)
                then (Fstuck, K) else (Fret (Rval w free), K))
          | None => Aloop
          end
      (* Success or loop, as [Acheck_obj]: no object for [ty] is not
         undefined behavior, the machine does not support it. *)
      | Ftypeinfo ty t free =>
          Amem (fun m c' =>
            (exists p, mem_type_info σ m ty t p /\ c' = (Fret (Rloc p free), K)) \/
            c' = (Floop, K))
      | Floop => Aloop
      | Fstuck => Astuck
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
      | Aretag ty b b' p c1 => mem_retag σ m ty b b' p m' /\ c' = c1
      | Aalloc_array ty n k =>
          (exists p, mem_alloc_array σ m ty n p m' /\ c' = k p) \/ (c' = c /\ m' = m)
      | Aclaim_array ty n p c1 =>
          (mem_claim_array σ m ty n p m' /\ c' = c1) \/ (c' = c /\ m' = m)
      | Aalloc_obj ty k =>
          (exists p, mem_alloc_obj σ m ty p m' /\ c' = k p) \/ (c' = c /\ m' = m)
      | Aclaim_obj ty p c1 =>
          (mem_claim_obj σ m ty p m' /\ c' = c1) \/ (c' = c /\ m' = m)
      | Acheck_obj ty p c1 =>
          ((exists m1, mem_claim_obj σ m ty p m1) /\ c' = c1 /\ m' = m) \/ (c' = c /\ m' = m)
      | Afree_obj ty p c1 => mem_free_obj σ m ty p m' /\ c' = c1
      | Aopen_struct cls p c1 => mem_open_struct σ m cls p m' /\ c' = c1
      | Aclose_struct cls p c1 => mem_close_struct σ m cls p m' /\ c' = c1
      | Aident op cls p c1 =>
          match op with
          | IOinit => (mem_identity σ m op cls p m' /\ c' = c1) \/ (c' = c /\ m' = m)
          | _ => mem_identity σ m op cls p m' /\ c' = c1
          end
      | Aatom ty op k => exists w, atom_step σ m ty op m' w /\ c' = k w
      | Abf_store p cls run f z c1 => mem_bf_store σ m p cls run f z m' /\ c' = c1
      | Anew ty ps k =>
          (exists pobj, mem_new_obj σ m ty ps pobj m' /\ c' = k pobj) \/ (c' = c /\ m' = m)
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
    eval_binop_pure (σ:=σ) tu' o t1 t2 t v1 v2 v' }.

(** ** Pure operators have no pointer result

[eval_binop_pure_well_typed] gives only [has_type_prop] for the result. For a
pointer result, that does not give [has_type] (a valid and aligned pointer,
[has_type_ptr']), which the rules need. No axiom of [semantics/operator.v]
gives a pointer result for [eval_binop_pure] (the pointer operators are in
[eval_binop_impure], whose results are well typed with [has_type]). This
class is the proposed minimal fix to BRiCk, taken here as an assumption. *)
Class OperatorPtr : Prop :=
{ eval_binop_pure_nonptr : forall (σ : genv) tu o t1 t2 t v1 v2 v' t',
    eval_binop_pure (σ:=σ) tu o t1 t2 t v1 v2 v' -> drop_qualifiers t <> Tptr t' }.
