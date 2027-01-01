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

The machine has two variants ([MachineVariant], the flag [complete]):

- The incomplete machine ([complete = false]) is the machine that the logic
  is adequate for ([adequacy.v]). It is the default variant: each file that
  does not select a variant gets it ([incomplete_machine]).
- The complete machine ([complete = true]) is the C++ semantics that the
  incomplete machine must become. No theorem is about it yet. The two
  variants differ only at the places that [Agap], [Fgap], [Adiff], [Atyped]
  and [or_incomplete] mark. The flag goes away when no such place is left.

Conventions:

- Undefined behavior is a configuration without a step whose action is
  [Astuck].
- The orders that C++ does not specify are nondeterministic steps.
- Resource exhaustion (a failed allocation) is a silent loop in both
  variants.
- A gap is C++ behavior that the incomplete machine does not model, an
  ill-typed AST, or a state that the machine does not expect. The
  incomplete machine loops silently at a gap. Thus, each rule of the logic
  for such a form holds vacuously, and adequacy says nothing about these
  executions.
- The complete machine must have the C++ behavior at each gap. At a gap that
  it models, the two variants differ ([Adiff]): the difference stays until
  the logic has a sound rule for that behavior. At a gap that it does not
  model yet ([Agap], [Fgap]), the complete machine stops with the action
  [Aunsupported]. That stop is not undefined behavior: it says that the
  semantics has work left.

The complete machine models these gaps of the incomplete machine (search
[Adiff], [Fdiff], [Atyped] and [or_incomplete]):

- an AST that fails a typing check ([Atyped], [static_ok]): a stop, not a
  loop;
- the steps that the memory decides ([or_incomplete]): no loop alternative;
- parameters of trivially destructible classes ([triv_param]);
- <<const>> objects of class type ([KFinit_const], [Fconst_each]);
- constructors and methods with a compiler-provided body;
- aggregates with bases ([KFagg_ident]);
- the builtin functions of [builtin_decode];
- variadic functions ([va_call]) and <<va_list>> ([va_op]);
- string literals ([Estring]) as glvalues and as initializers of arrays;
- <<return>> where the copy can be elided ([Sreturn_nrvo]), without the
  elision;
- discarded class prvalues and discarded bit-field glvalues;
- a qualified <<void>> result type;
- <<T{}>> at pointer types and at enumeration types, <<T{e}>> at each
  scalar type, arrays of pointers and of enumerations without initializers;
- the initializers [Ecast Cuser], [Ecast (Cctor _)], [Eimplicit] and
  [Elambda] of class objects; the glvalue casts [Cnoop] and [Cuser];
- a <<switch>> whose body is one statement;
- arrays whose elements are not scalar objects (local variables with an
  initializer, constructor calls for each element, destruction), and
  classes with fields of array type or of reference type ([struct_ok_c]);
- statement expressions ([Estmt]);
- new-expressions for one object of class type, delete-expressions for one
  object ([KFdelete]), and the allocation and deallocation functions of the
  C++ runtime ([BOalloc], [BOdealloc], [BOsecond]); the functions of the C
  library on the bytes of objects ([BOmem]);
- the calls of deallocation functions with a body in delete-expressions
  ([Fdealloc]), also destroying ones;
- new-expressions and delete-expressions for arrays ([KFnew_bound],
  [KFnew_arr], [KFdelete_arr], [array_overhead]);
- unions: initializer lists, constructors, destructors, and the defaulted
  copy and move operations ([Fopen_union], [KFdtor_union], [Fucopy]);
- structured bindings ([Fbindings]) and variables with static storage
  duration and block scope ([static_next]);
- classes with virtual bases: the construction and the destruction of a
  complete object and of a base subobject ([plan_vctor], [Fbase_ctor],
  [Fvdestroy]), the conversion to a virtual base ([KFvbcast]), and the
  virtual calls that the dispatch through a virtual base gives
  ([Fvimpl]); the functions of the C library on the bytes of objects;
- pointers to members ([Vmember_ptr]): the creation, the null value, the
  comparison ([mptr_eq]), <<.*>>, <<->*>> and the calls through them
  ([plan_mptr], [plan_mptr_call]);
- exceptions: <<throw>>, <<try>> and the handlers, function-try-blocks, the
  unwinding of scopes, calls, constructors, destructors, arrays, aggregates
  and new-expressions, and <<noexcept>> ([plan_unwind], [plan_handlers]).

The complete machine stops ([Aunsupported]) at the other gaps (search [Agap]
and [Fgap]). The largest are: the call of <<std::terminate>>
([Fterminate]), the exceptions that leave the
construction of a class with virtual bases or of a union, handlers for a
class with virtual bases, some handlers whose type contains the type of a
function ([has_fn_type]), exceptions with compiler flags that turn them off
([can_unwind]), delegating constructors and virtual
destructors in delete-expressions of classes with virtual bases, an
assignment that changes the active member of a union, <<volatile>> objects,
under-aligned objects ([Trealigned]), defaulted bodies of constructors and
methods of classes that are not unions, delegating constructors, the
conversions of pointers to members (to <<bool>>, to a derived class, to a base
class), pointers to specializations of member function templates and to
members of anonymous unions, the conversions between pointers and integers,
and the start and the end of the program.

The function [plan] gives the next [action] of each configuration. The step
relation [mstep] is the interpretation of that action. Thus, [plan] is total
by construction, and it computes on a concrete AST.

The memory is abstract ([MachineMem]). The file [state_interp.v] gives the
laws that connect it to the points-to predicates of the logic.
*)

Require Import iris.program_logic.language.

Require Import skylabs.lang.cpp.logic.
Require Import skylabs.lang.cpp.logic.dispatch.
Require Import skylabs.prelude.arith.builtins.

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
  access. A valid reference has the alignment of [ty]; for a class with
  virtual bases, that of a base class subobject ([vs_nv_alignment]).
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
- [mem_abandon σ m p m']: [m'] is [m] after the end of the storage at [p] of
  a complete object whose initialization an exception stopped. The
  constructed subobjects are destroyed before this step. The storage can be
  in each state: kept by the machine, owned by the program, or open.
- [mem_keep_obj σ m ty p m']: [m'] is [m] after the machine takes back the
  storage at [p] of a complete object of class type [ty] whose
  initialization an exception stopped, or that an exception destroyed. The
  machine keeps the storage, as after [mem_alloc_obj]: a handler can
  initialize the result object of the function again.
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
- [mem_alloc_storage σ m k n p m']: [m'] is [m] with [n] new bytes of
  storage at [p]: the effect of an allocation function of the C++ runtime
  of the family [k]. Only the complete machine uses it.
- [mem_free_storage σ m k osz p m']: [m'] is [m] without the storage at [p]
  that [mem_alloc_storage] gave: the effect of a deallocation function of
  the C++ runtime of the family [k]; [osz] is the size that a sized
  deallocation function gets. No result is undefined behavior: [p] is not
  the start of such storage (for example, a second deallocation), the
  family is not that of the allocation, or the size is not the size of the
  allocation ([basic.stc.dynamic.deallocation], [new.delete.single]). The
  family [AKnew] also has a result for storage of [AKnew_array]: the default
  <<operator new[]>> gives storage of <<operator new>>
  ([new.delete.array]). Only the complete machine uses it.
- [mem_end_new σ m md ty p ps m']: the object at [p] has the record of a
  new-expression with the allocated type [ty], up to qualifiers
  ([mem_new_obj]); [ps] is the storage of the record. No such object is
  undefined behavior ([expr.delete]/2). The mode [md] tells the change of
  the record in [m'] ([end_new_mode]). Only the complete machine uses it.
- [mem_new_array σ m ety p n]: the object at [p] is an array of [n]
  elements of type [ety], up to qualifiers, that a new-expression created
  ([mem_new_obj] at the type [Tarray ety n]). A delete-expression for an
  array reads [n] from the memory. No such array is undefined behavior
  ([expr.delete]/2). Only the complete machine uses it.
- [mem_open_union σ m cls oi p m']: [m'] is [m] after the storage at [p],
  which the program owns ([mem_claim_obj]), becomes an object of the union
  [cls]. With [oi = Some i], the member number [i] is the active member:
  the memory has uninitialized storage for it (as [mem_open_struct] for a
  field). With [oi = None], the union has no active member. Only the
  complete machine uses this operation and the next three.
- [mem_close_union σ m cls p m']: [m'] is [m] after the end of the union
  object of class [cls] at [p]: the storage of its active member ends, and
  the program owns the storage of the union again ([class.dtor]/14: the
  destructor of a union does not destroy the active member).
- [mem_copy_union σ m cls src dst m']: [m'] is [m] after the union object
  of class [cls] at [dst], or the storage at [dst] that the program owns,
  becomes a union object with the active member and the value of the
  union object at [src] ([wp_union_copy], [wp_union_self_copy]: the
  defaulted copy and move operations of a union copy the object
  representation, [class.copy.ctor]/13, [class.copy.assign]/13).
- [mem_union_active σ m cls p oi]: the union object of class [cls] at [p]
  has the active member [oi].
- [mem_vbases σ m cls p vps m']: [m'] is [m] after the machine picks the
  locations [vps] of the virtual bases of the complete object of class
  [cls] at [p] ([wp_vbase_locations], [vbase_facts]); [vps] has each
  virtual base of [cls] with its location. The memory keeps storage for
  each virtual base. Only the complete machine uses this operation and
  the next three.
- [mem_vbase σ m cls vb p pvb]: the virtual base [vb] of the object of
  class [cls] at [p] is at [pvb] ([vbase_ptr]).
- [mem_vb_identity σ m enter cls p m']: [m'] is [m] after a change of the
  identity of the virtual bases of the object of class [cls] at [p]. With
  [enter], they are settled for [cls] ([wp_enter_vbases]: the path of a
  virtual base [vb] is [[cls; vb]]). Else each one has its own identity
  ([wp_resettle_vbases], [wp_leave_vbases]: the path is [[vb]]).
- [mem_vphase σ m phase vb pvb pd]: [pd] is the object of class [phase]
  with the identity path [[phase]] whose virtual base [vb] is at [pvb]
  ([vimpl_call]).
- [mem_fn_run σ m f vs v m']: the function [f] of the C library on the
  bytes of objects, with the arguments [vs], gives the result [v] and the
  memory [m'] ([cstring.syn]). No result is undefined behavior. Only the
  complete machine uses it.
- [mem_static σ m nm st]: the variable [nm] with static storage duration
  and block scope has the initialization state [st]
  ([static_initialized]). Only the complete machine uses it.
- [mem_static_set σ m nm st m']: [m'] is [m] with the initialization state
  [st] for [nm]. Only the complete machine uses it.
*)

(** An identity change of an object ([mem_identity]). *)
Variant ident_op : Set := IOinit | IOrevert | IOsettle.

(** The initialization state of a variable with static storage duration and
    block scope ([init_state] of the logic): not initialized, in
    initialization, initialized. *)
Variant static_state : Set := SSnone | SSrunning | SSdone.
#[global] Instance static_state_eq_dec : EqDecision static_state.
Proof. solve_decision. Defined.

(** The functions of the C library that read and write the bytes of
    objects. *)
Variant mem_fn : Set :=
| MFmemcpy | MFmemmove | MFmemset | MFmemcmp | MFmemchr | MFstrlen | MFstrcmp | MFstrncmp.
#[global] Instance mem_fn_eq_dec : EqDecision mem_fn.
Proof. solve_decision. Defined.

(** The family of an allocation function and of its deallocation function:
    <<malloc>> and <<free>>, <<operator new>> and <<operator delete>>,
    <<operator new[]>> and <<operator delete[]>>. *)
Variant alloc_kind : Set := AKmalloc | AKnew | AKnew_array.
#[global] Instance alloc_kind_eq_dec : EqDecision alloc_kind.
Proof. solve_decision. Defined.

(** The change of the record of a new object ([mem_end_new]). *)
Variant end_new_mode : Set :=
| ENdelete
  (* ^^ a delete-expression that destroys the object: the record ends *)
| ENbase
  (* ^^ a delete-expression that calls a destroying operator delete: [p] can
     also be a base class subobject of the object of the record
     ([expr.delete]/2, /3). The record stays, because the function can delete
     the object with another delete-expression. *)
| ENplaced.
  (* ^^ no delete-expression: a non-allocating allocation function gave the
     storage of the array at [p]. The record stays, but a delete-expression
     for the array is undefined behavior ([expr.delete]/2). *)

(** The operations on the variable arguments of a call ([varargsR]) and on
    the objects of type <<va_list>>. [d] is the number of the running
    functions ([call_depth]): the memory uses it for the rules on the
    function that uses a <<va_list>> ([cstdarg.syn], C17 7.16). *)
Variant va_op : Type :=
| VAalloc (va : list (type * ptr))
  (* ^^ the variable arguments [va] of a new call; the result is a pointer
     to them *)
| VAfree (p : ptr)
| VAlist
  (* ^^ a new object of type <<va_list>>, with an indeterminate value; the
     result is a pointer to it *)
| VAunlist (p : ptr)       (* the end of a <<va_list>> object *)
| VAstart (d : nat) (ap va : ptr)
| VAarg (d : nat) (param : bool) (ap : ptr) (ty : type)
  (* ^^ the result is the value of the next argument. [param]: the operand of
     <<va_arg>> is a parameter of type <<va_list>>, thus a pointer to the
     object of the caller. After that, the caller can only call <<va_end>>
     (C17 7.16/3). This rule is not for a function that gets a pointer to a
     <<va_list>> (the footnote there). *)
| VAcopy (d : nat) (dst src : ptr)
| VAend (d : nat) (ap : ptr).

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
; mem_abandon : genv -> mem -> ptr -> mem -> Prop
; mem_keep_obj : genv -> mem -> type -> ptr -> mem -> Prop
; mem_open_struct : genv -> mem -> globname -> ptr -> mem -> Prop
; mem_close_struct : genv -> mem -> globname -> ptr -> mem -> Prop
; mem_identity : genv -> mem -> ident_op -> globname -> ptr -> mem -> Prop
; mem_type_info : genv -> mem -> type -> type -> ptr -> Prop
; mem_bf_load : genv -> mem -> ptr -> globname -> ident -> ident -> Z -> Prop
; mem_bf_store : genv -> mem -> ptr -> globname -> ident -> ident -> Z -> mem -> Prop
; mem_new_obj : genv -> mem -> type -> ptr -> ptr -> mem -> Prop
; mem_alloc_storage : genv -> mem -> alloc_kind -> N -> ptr -> mem -> Prop
; mem_free_storage : genv -> mem -> alloc_kind -> option N -> ptr -> mem -> Prop
; mem_end_new : genv -> mem -> end_new_mode -> type -> ptr -> ptr -> mem -> Prop
; mem_new_array : genv -> mem -> type -> ptr -> N -> Prop
; mem_open_union : genv -> mem -> globname -> option nat -> ptr -> mem -> Prop
; mem_close_union : genv -> mem -> globname -> ptr -> mem -> Prop
; mem_copy_union : genv -> mem -> globname -> ptr -> ptr -> mem -> Prop
; mem_union_active : genv -> mem -> globname -> ptr -> option nat -> Prop
; mem_static : genv -> mem -> name -> static_state -> Prop
; mem_static_set : genv -> mem -> name -> static_state -> mem -> Prop
; mem_fn_run : genv -> mem -> mem_fn -> list val -> val -> mem -> Prop
; mem_vbases : genv -> mem -> globname -> ptr -> list (globname * ptr) -> mem -> Prop
; mem_vbase : genv -> mem -> globname -> globname -> ptr -> ptr -> Prop
; mem_vb_identity : genv -> mem -> bool -> globname -> ptr -> mem -> Prop
; mem_vphase : genv -> mem -> globname -> globname -> ptr -> ptr -> Prop
; mem_va : genv -> mem -> va_op -> val -> mem -> Prop }.

(** ** The two variants of the machine *)

(** The variant of the machine. [complete = false]: the machine loops at each
    gap, and the logic is adequate for it. [complete = true]: the machine is
    the C++ semantics; where it does not model a gap yet, it stops with
    [Aunsupported]. The class is a boolean, so that both variants are terms:
    [plan (CF:=true)] and [plan (CF:=false)]. *)
Class MachineVariant : Set := complete : bool.

(** ** Builtin functions

The builtin functions that the complete machine runs ([wp_builtin] in
[logic/builtins.v]). A builtin function reads its argument objects, computes
one value, and puts the value in a new result object ([wp_builtin_func]). *)
Variant builtin_op : Set :=
| BOfirst                  (* the result is the first argument *)
| BOffs (sz : int_rank.t)
| BOctz (sz : int_rank.t)
| BOclz (sz : int_rank.t)
| BObswap (w : bitsize)
| BOunreachable            (* a call is undefined behavior *)
| BOalloc (k : alloc_kind)
  (* ^^ an allocation function: the first argument is the size *)
| BOdealloc (k : alloc_kind) (sized : bool)
  (* ^^ a deallocation function: the first argument is the storage; if
     [sized], the second argument is the size *)
| BOsecond                 (* the result is the second argument (placement <<operator new>>) *)
| BOmem (f : mem_fn)
  (* ^^ a function of the C library on the bytes of objects: a step on the
     memory ([Amem_fn]) *)
| BOconst (z : Z)          (* the result is the integer [z] *)
| BOva_end                 (* <<va_end>> ([VAend]) *)
| BOva_copy.               (* <<va_copy>> ([VAcopy]) *)

Definition builtin_decode (b : BuiltinFn) : option builtin_op :=
  let named (s : BuiltinFn) := bool_decide (b = s) in
  if named "__builtin_expect"%pstring || named "move"%pstring || named "forward"%pstring ||
     named "__builtin_addressof"%pstring || named "__addressof"%pstring ||
     named "__builtin_launder"%pstring then Some BOfirst
  (* The evaluation of the machine is not a constant evaluation
     ([meta.const.eval]). *)
  else if named "__builtin_is_constant_evaluated"%pstring then Some (BOconst 0)
  else if named "__builtin_ffs"%pstring then Some (BOffs int_rank.Iint)
  else if named "__builtin_ffsl"%pstring then Some (BOffs int_rank.Ilong)
  else if named "__builtin_ffsll"%pstring then Some (BOffs int_rank.Ilonglong)
  else if named "__builtin_ctz"%pstring then Some (BOctz int_rank.Iint)
  else if named "__builtin_ctzl"%pstring then Some (BOctz int_rank.Ilong)
  else if named "__builtin_ctzll"%pstring then Some (BOctz int_rank.Ilonglong)
  else if named "__builtin_clz"%pstring then Some (BOclz int_rank.Iint)
  else if named "__builtin_clzl"%pstring then Some (BOclz int_rank.Ilong)
  else if named "__builtin_clzll"%pstring then Some (BOclz int_rank.Ilonglong)
  else if named "__builtin_bswap16"%pstring then Some (BObswap bitsize.W16)
  else if named "__builtin_bswap32"%pstring then Some (BObswap bitsize.W32)
  else if named "__builtin_bswap64"%pstring then Some (BObswap bitsize.W64)
  else if named "__builtin_bswap128"%pstring then Some (BObswap bitsize.W128)
  else if named "__builtin_unreachable"%pstring then Some BOunreachable
  else if named "operator new"%pstring then Some (BOalloc AKnew)
  else if named "operator new[]"%pstring then Some (BOalloc AKnew_array)
  else if named "malloc"%pstring || named "__builtin_malloc"%pstring then Some (BOalloc AKmalloc)
  else if named "operator delete"%pstring then Some (BOdealloc AKnew false)
  else if named "operator delete(sized)"%pstring then Some (BOdealloc AKnew true)
  else if named "operator delete[]"%pstring then Some (BOdealloc AKnew_array false)
  else if named "operator delete[](sized)"%pstring then Some (BOdealloc AKnew_array true)
  else if named "free"%pstring || named "__builtin_free"%pstring then Some (BOdealloc AKmalloc false)
  else if named "operator new(placement)"%pstring then Some BOsecond
  else if named "__builtin_va_end"%pstring then Some BOva_end
  else if named "__builtin_va_copy"%pstring then Some BOva_copy
  else if named "memcpy"%pstring || named "__builtin_memcpy"%pstring then Some (BOmem MFmemcpy)
  else if named "memmove"%pstring || named "__builtin_memmove"%pstring then Some (BOmem MFmemmove)
  else if named "memset"%pstring || named "__builtin_memset"%pstring then Some (BOmem MFmemset)
  else if named "memcmp"%pstring || named "__builtin_memcmp"%pstring then Some (BOmem MFmemcmp)
  else if named "memchr"%pstring || named "__builtin_memchr"%pstring ||
          named "__builtin_char_memchr"%pstring then Some (BOmem MFmemchr)
  else if named "strlen"%pstring || named "__builtin_strlen"%pstring then Some (BOmem MFstrlen)
  else if named "strcmp"%pstring || named "__builtin_strcmp"%pstring then Some (BOmem MFstrcmp)
  else if named "strncmp"%pstring || named "__builtin_strncmp"%pstring then Some (BOmem MFstrncmp)
  else None.

(** [m_builtin σ op vs v]: the builtin [op] gives [v] for the arguments
    [vs]. No result is undefined behavior: <<__builtin_unreachable>>, and the
    count of the zeros of 0. [BOalloc] and [BOdealloc] are not here: they are
    steps on the memory ([Aalloc_storage], [Afree_storage]). The names of
    [builtin_decode] that start with <<operator>> are not names that cpp2v
    prints: a program loader gives
    them to the functions of the C++ runtime that a translation unit declares
    without a body ([mem_code]). *)
Definition m_builtin (σ : genv) (op : builtin_op) (vs : list val) (v : val) : Prop :=
  match op , vs with
  | BOfirst , w :: _ => v = w
  | BOffs sz , [Vint n] => v = Vint (first_set (int_rank.bitsize (genv_abi σ) sz) n)
  | BOctz sz , [Vint n] =>
      n <> 0%Z /\ v = Vint (trailing_zeros (int_rank.bitsize (genv_abi σ) sz) n)
  | BOclz sz , [Vint n] =>
      n <> 0%Z /\ v = Vint (leading_zeros (int_rank.bitsize (genv_abi σ) sz) n)
  | BObswap w , [Vint n] => v = Vint (bswap w n)
  | BOsecond , _ :: w :: _ => v = w
  | BOconst z , _ => v = Vint z
  | _ , _ => False
  end.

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
| Obf_assign (ty : type)
  (* ^^ an assignment to a glvalue that can be a bit-field ([Ebf_assign]) *)
| Omptr_eq (neg : bool)
  (* ^^ the comparison of two pointers to members: <<==>>, or <<!=>> if [neg]
     ([mptr_eq]). Only the complete machine makes this operation and the next
     two. *)
| Omptr_field (cls : globname) (ty : type)
  (* ^^ the member of type [ty] of an object of the class [cls] that a pointer
     to data member gives: <<o.*pm>>, <<p->*pm>> *)
| Omptr_fun (cls : globname).
  (* ^^ the member function that a pointer to member function gives for a call
     on an object of the class [cls]: <<(o.*pf)(..)>>, <<(p->*pf)(..)>> *)

(** An item of the evaluation of a function call ([wp_args]): the function
    operand, or an argument with the type of its parameter. *)
Variant call_item : Type :=
| CIfun (e : Expr)
| CIarg (ty : type) (e : Expr)
| CIobj (arrow : bool) (e : Expr)
  (* ^^ the object of a member call ([read_arrow]) *)
| CImptr (arrow : bool) (e pf : Expr).
  (* ^^ the function operand <<e.*pf>> or <<e->*pf>> ([arrow]) of a call: the
     item gives the object, and the value of [pf] gives the end of the call
     ([mptr_fin]). Only the complete machine makes this item. *)

(** The data for the end of a function call: the mode of the call, the type
    of the function, the type of the call expression, and the parameter
    types. *)
Inductive call_fin : Type :=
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
| CallVa (vts : list type) (fin : call_fin)
  (* ^^ the call [fin] of a variadic function: the last items are the
     variable arguments, of the types [vts] *)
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
| CallGIFin (fty : type) (fp : ptr) (p : ptr) (ts : list type)
  (* ^^ [CallMFin], [CallVFin], [CallSFin] and [CallGFin] for a call that
     initializes the object at [p] ([wp_init_member_call],
     [wp_init_operator_call]): the end of the call is [KFinit_ret] *)
| CallVbFin (fty : type) (cnd : obj_name) (this : ptr) (ts : list type) (cls : globname)
  (* ^^ the construction of a complete object of the class [cls] with
     virtual bases at [this] by the constructor [cnd]
     ([wp_init_complete_vstruct]): each item is an argument. Only the
     complete machine makes this call. *)
| CallPFin (vc : vcat) (fty : type) (rty : type) (ts : list type)
| CallPIFin (fty : type) (p : ptr) (ts : list type).
  (* ^^ a call through a pointer to member function: the first item is
     [CImptr]. The end of this item replaces [CallPFin] with [CallMFin] or
     [CallVFin], and [CallPIFin], for a call that initializes the object at
     [p], with [CallMIFin] or [CallVIFin] ([mptr_fin]). Only the complete
     machine makes these calls. *)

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
| IIfield (ty : type) (f : field_name.t) (oe : option Expr)
| IInvbase (b : globname) (e : Expr).
  (* ^^ a base class [b] that has virtual bases: its constructor constructs
     the non-virtual part only ([wp_base_ctor_call]). Only the complete
     machine makes this item. *)

(** An item of the end of the lifetime of a class object, after the body of
    its destructor ([wp_dtor]): the destruction of the subobject at the
    offset [o] of the kind [k] (a field or a base), the identity change
    after the fields ([wp_revert_identity]), and the identity change before
    the destructor of the base [b] ([wp_settle_identity]). *)
Variant dtor_item : Type :=
| DIsub (o : offset) (k : fld_kind)
| DIrevert
| DIsettle (b : globname)
| DIvsub (o : offset) (c : globname)
  (* ^^ the destruction of the base subobject of the class [c] with virtual
     bases at the offset [o]: the non-virtual part only
     ([wp_base_destructor]). Only the complete machine makes this item. *)
| DImut (o : offset) (c : globname)
  (* ^^ the <<const>> subobject of the class [c] at the offset [o] becomes
     mutable: <<const>> has no effect during the destruction
     ([class.dtor]/5). Only the complete machine makes this item. *)
| DIend.
  (* ^^ the end of the items without the end of the object: the constructor
     of the object did not finish. Only the complete machine makes this
     item. *)

(** A finished part of the initialization of an array or of an aggregate: an
    object, or the temporaries of an initializer. *)
Variant init_part : Type :=
| PTobj (p : ptr) (ty : type)
| PTfree (f : FreeTemps.t).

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
| Fbuiltin (op : builtin_op) (rty : type) (pending : list (type * ptr)) (vs : list val)
  (* ^^ the call of a builtin function: the read of the argument objects
     [pending] (the values so far are [vs], the last value first), then the
     result. Only the complete machine makes this focus ([enter_code]). *)
| Fstores (ty : type) (c : bool) (p : ptr) (items : list (N * val))
  (* ^^ the store of each value of [items] to the element of the array at
     [p] with its index. Only the complete machine makes this focus, for
     string literals. *)
| Fbuiltin_res (rty : type) (v : val)
  (* ^^ the new result object of a builtin function, with the value [v] *)
| Fconst_each (from to : cQp.t) (parts : list (ptr * decltype))
  (* ^^ [Fconst] for each part of a class object or of an array. Only the
     complete machine makes this focus ([plan_const]). *)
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
| Ffree_storage (ak : alloc_kind) (p : ptr) (r : res)
  (* ^^ the end of the storage at [p] of the family [ak]
     ([Afree_storage]), then the result [r]. *)
| Fdealloc (op : obj_name * delete_operator.t) (ty : type) (sz : N) (p : ptr) (r : res)
  (* ^^ the call of the deallocation function [op] for an object of type
     [ty], then the result [r] ([wp_invoke_delete]). [p] is the pointer that
     the allocation function gave, or the object if [op] is a destroying
     operator delete; [sz] is the size argument. Only the complete machine makes this focus, for a
     delete-expression. *)
| Fopen_union (cls : globname) (oi : option nat) (p : ptr) (f : focus)
  (* ^^ the start of the object of the union [cls] at [p] with the active
     member [oi] ([Aopen_union]), then [f]. Only the complete machine makes
     this focus and the next two. *)
| Fucopy_ref (cls : globname) (srcp dst : ptr) (asg : bool)
  (* ^^ a defaulted copy or move operation of the union [cls]: the read of
     the reference parameter at [srcp], then [Fucopy] *)
| Fucopy (cls : globname) (src dst : ptr) (asg : bool)
  (* ^^ the copy of the union object at [src] to [dst] ([Acopy_union]),
     then the result: for an assignment operator ([asg]), a reference to
     [dst]; for a constructor, an object of type <<void>> *)
| Fbindings (tu : translation_unit) (ρi : region) (ds : list BindingDecl)
    (ρ : region) (free : FreeTemps.t)
  (* ^^ the bindings [ds] of a structured binding declaration
     ([wp_destructure]); their initializers run in [ρi]. Only the complete
     machine makes this focus and the next one. *)
| Fstatic_set (nm : name) (st : static_state) (f : focus)
  (* ^^ the change of the initialization state of the variable [nm]
     ([Astatic_set]), then [f] *)
| Fvctor (tu : translation_unit) (cls : globname) (cnd : obj_name) (this : ptr) (ps : list ptr)
  (* ^^ the construction of a complete object of the class [cls] with
     virtual bases at [this], after the arguments [ps]: the locations of
     the virtual bases ([Avbases]), then [Fvbind]. Only the complete
     machine makes this focus and the next nine. *)
| Fvbind (ts : list (ident * decltype)) (args : list ptr) (ρ : region)
    (consts : list (ptr * decltype)) (tu : translation_unit)
    (items : list (globname * ptr * Expr))
  (* ^^ the binding of the parameters of the constructor for the
     initializers of the virtual bases ([bind_vars]), then these
     initializers ([Fvb_inits]), then the parameters are mutable again *)
| Fvb_inits (tu : translation_unit) (ρ : region) (items : list (globname * ptr * Expr))
  (* ^^ the initialization of the virtual bases [items] in order
     ([wpi_vbases]): the class, the location, the initializer *)
| Fbase_ctor (tu : translation_unit) (ρ : region) (b : globname) (pb : ptr) (e : Expr)
  (* ^^ the constructor call [e] on the non-virtual part of the object of
     the class [b] with virtual bases at [pb] ([wp_base_ctor_call]) *)
| Fvb_ident (enter : bool) (cls : globname) (p : ptr) (f : focus)
  (* ^^ the change of the identity of the virtual bases of the object of
     class [cls] at [p] ([Avb_ident]), then [f] *)
| Fident (op : ident_op) (cls : globname) (p : ptr) (f : focus)
  (* ^^ the identity change [op] ([Aident]), then [f] *)
| Fvdestroy (tu : translation_unit) (cls : globname) (p : ptr) (whole : bool)
  (* ^^ the destruction of the object of the class [cls] with virtual bases
     at [p]: a complete object ([whole], [wp_destroy_vstruct]), or the
     non-virtual part of a base subobject ([wp_base_destructor]) *)
| Fvb_dtors (tu : translation_unit) (cls : globname) (p : ptr) (vbs : list globname)
  (* ^^ the destruction of the virtual bases [vbs] of the complete object
     of class [cls] at [p], in order ([wpd_vbases]) *)
| Ffree_obj (ty : type) (p : ptr)
  (* ^^ the deallocation of the storage of the object at [p]
     ([Afree_obj]) *)
| Farrloop (tu : translation_unit) (ρ : region) (ety : type) (trg : ptr) (init : Expr)
    (idxp : ptr) (ixs : list N) (free : FreeTemps.t)
  (* ^^ [Earrayloop_init] ([_arrayloop_init]): for each index of [ixs], the
     store of the index to the variable at [idxp], then the initialization
     of the element of [trg] by [init]; at the end, the deallocation of the
     variable. [free] are the temporaries of the source. *)
| Fvimpl (tq : type_qualifiers) (fty : type) (this : ptr) (args : list ptr)
    (r : dispatch.vimpl)
  (* ^^ the call of the final overrider [r] that the dispatch through a
     virtual base gives ([vimpl_call]) *)
| Fend_new (md : end_new_mode) (ty : type) (p : ptr) (f : focus)
  (* ^^ the step [Aend_new] for the object of type [ty] at [p], then [f].
     Only the complete machine makes this focus. *)
| Fforward (ak : alloc_kind) (pp psz : ptr) (f : focus)
  (* ^^ a default sized deallocation function calls a function that the
     program defines ([f]). Before, the memory checks that the storage whose
     address is in the object at [pp] is from an allocation function of the
     family [ak], with the size that is in the object at [psz]. Only the
     complete machine makes this focus. *)
| Fdelete (op : obj_name * delete_operator.t) (ty ety : type) (sz ov : N) (p : ptr) (r : res)
  (* ^^ the deletion of the object of type [ty] at [p], if [op] is not a
     destroying operator delete: the end of its record ([Aend_new]), its
     destruction, then the call of [op] ([Fdealloc]) with the pointer that
     the allocation function gave. This is the storage of the object without
     the [ov] bytes before an array; [ety] has the alignment of the storage.
     Only the complete machine makes this focus. *)
| Funwind (tu : translation_unit) (ty : type) (p : ptr) (done : bool) (free : FreeTemps.t)
  (* ^^ the exception object of type [ty] at [p] is thrown: the destruction
     of the temporaries [free], then the unwinding of the frames
     ([plan_unwind]). [done]: the initialization that the next frame waits
     for is complete, and its object must be destroyed. Only the complete
     machine makes this focus and the next two. *)
| Fparts (tu : translation_unit) (ps : list init_part)
  (* ^^ the destruction of the parts [ps] in order, without the end of the
     storage of the objects *)
| Fterminate
  (* ^^ the call of <<std::terminate>> ([except.terminate]): the machine
     does not model the end of the program *)
| Floop
| Funsupported
  (* ^^ the complete machine stops here: it does not model this behavior yet
     ([Aunsupported]). The incomplete machine does not make this focus. *)
| Fstuck.

Inductive frame : Type :=
(* exceptions *)
| KFthrow (tu : translation_unit) (ty : type) (p : ptr)
  (* ^^ after the initialization of the exception object of type [ty] at
     [p]: the exception is thrown. Only the complete machine makes this
     frame and the next ones until [KFno_unwind]. *)
| KFunwind (tu : translation_unit) (ty : type) (p : ptr) (done : bool) (free : FreeTemps.t)
  (* ^^ after a destruction in the unwinding for the exception object at
     [p]: the temporaries [free], then the other frames ([Funwind]) *)
| KFtry (tu : translation_unit) (ρ : region) (rethrow : bool)
    (hs : list (Handler_ type Expr Stmt))
  (* ^^ under a try-block with the handlers [hs]. [rethrow]: the end of a
     handler throws the exception again (a function-try-block of a
     constructor or a destructor, [except.handle]/14). *)
| KFcatch (tu : translation_unit) (s : Stmt)
  (* ^^ after the declaration of the parameter of a handler: its body [s] *)
| KFhandler (tu : translation_unit) (ty : type) (p : ptr) (rethrow : bool)
  (* ^^ under an active handler: the exception object of type [ty] at [p]
     is the currently handled exception *)
| KFnoexcept
  (* ^^ under the call of a function that does not let an exception out
     ([except.spec]/5) *)
| KFctor (cls : globname) (p : ptr)
  (* ^^ under the body of a constructor of the class [cls] for the object at
     [p]: all subobjects are constructed *)
| KFparts (tu : translation_unit) (arr : bool) (ps : list init_part) (cur : option (ptr * type))
  (* ^^ under the initialization of the elements of an array or of an
     aggregate: [ps] are the finished parts, the last one first, and [cur]
     is the element in initialization. [arr]: an array; else the order of the
     unwinding has no choice ([plan_unwind]). *)
| KFpart (tu : translation_unit) (ps : list init_part)
  (* ^^ after the destructor call for one element of [Fparts]: the other
     elements *)
| KFnew_guard (tu : translation_unit) (cleanup : option (new_cleanup.t name type))
    (nargs : nat) (storage : option (alloc_kind * ptr * N * (type * ptr)))
  (* ^^ under a new-expression with [nargs] placement arguments. [storage]
     is the storage that the allocation function gave, with its size, and the
     new object in it with its type. If
     the initialization exits by an exception, the deallocation function
     [cleanup] frees it ([expr.new]/27). *)
| KFno_unwind
  (* ^^ under an initialization or a call for which the machine does not model
     the unwinding *)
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
| KFbf_discard
  (* ^^ the discard of a bit-field glvalue (the result is an [Rbf]). Only the
     complete machine makes this frame ([plan_discard]). *)
| KFaddrof
| KFderef (ty : type)
| KFcond (vc : vcat) (ty : type) (tu : translation_unit) (ρ : region) (th el : Expr)
(** [Eif2]: after the common operand ([plan_cond2_common]). The frame binds
    its location to [localname.opaque n] and evaluates the test. *)
| KFcond2 (vc : vcat) (tu : translation_unit) (ρ : region) (n : N)
    (tst th el : Expr)
(** [Eif2]: the frame selects a branch. [free1] destroys the temporaries of
    the common operand. *)
| KFcond2_br (vc : vcat) (tty : type) (tu : translation_unit) (ρ : region)
    (th el : Expr) (free1 : FreeTemps.t)
| KFclean (tu : translation_unit)
| KFinit_clean (tu : translation_unit)
  (* ^^ after the initialization of [Eandclean e] ([wp_init_clean]): the
     destruction of the temporaries *)
| KFint2bool (ty : type)
| KFptr2bool
| KFintegral (tu : translation_unit) (from to : type)
| KFfloat (tu : translation_unit) (from to : type)
| KFany_nan (ty : type)
    (* ^ the bits of a NaN of type [ty] are not fully specified ([m_any_nan]) *)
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
| KFext (ty : type) (p : ptr) (owner : temp_owner)
  (* ^^ after the initialization of the temporary object of type [ty] at [p]
     whose lifetime a declaration extends ([Eextended_temp]): its location.
     The destruction of the object goes to the declaration ([attach_ext]). *)
| KFdecl_ext (tu : translation_unit) (ρ : region) (free ext : FreeTemps.t)
  (* ^^ [KFdecl] for a declaration with lifetime-extended temporaries: [free]
     destroys the variable, and [ext] the temporaries, the last one first
     ([ext_free]) *)
| KFcast_ref
  (* ^^ under an explicit cast to a reference ([ext_early]) *)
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
| KFinit_cond2 (tu : translation_unit) (ρ : region) (n : N) (ty : type) (p : ptr)
    (tst th el : Expr)
  (* ^^ after the common operand of [Eif2] ([wp_init_condition2]): the frame
     binds its location to [localname.opaque n] and evaluates the test. The
     conditional initializes the object of type [ty] at [p]. *)
| KFinit_cond2_br (tty : type) (tu : translation_unit) (ρ : region) (ty : type) (p : ptr)
    (th el : Expr) (free1 : FreeTemps.t)
  (* ^^ after the test of type [tty] of [Eif2]: the initialization with a
     branch. [free1] destroys the temporaries of the common operand. *)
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
| KFva_start (va : ptr)
  (* ^^ <<va_start>>: the operand gives a pointer to the <<va_list>> *)
| KFva_arg (param : bool) (ty : type)
  (* ^^ <<va_arg>> at the type [ty] ([Eva_arg]); [param] is as in [VAarg] *)
| KFstmt_expr
  (* ^^ under the frame [KFcall_ret] of a statement expression ([Estmt]): its
     [KFcall] is not the call of a function ([call_depth]). Only the complete
     machine makes this frame. *)
| KFcall (ret : type) (consts : list (ptr * decltype))
  (* ^^ after the body of a function: the <<const>> parameters [consts]
     become mutable again *)
| KFcallee (ret : type) (rt : ReturnType)
  (* ^^ after that: the result of the function *)
| KFbind (ts : list (ident * decltype)) (args : list ptr) (ρ : region)
    (consts : list (ptr * decltype)) (body : Stmt) (ret : type)
  (* ^^ after one <<const>> parameter became constant: the other parameters *)
| KFmutables (consts : list (ptr * decltype))
| KFagg_ident (tu : translation_unit) (ρ : region) (cls : globname) (p : ptr)
    (items : list (ptr * type * Expr))
  (* ^^ after the bases of an aggregate: the identity of the object
     ([wp_init_identity]), then the fields [items]. Only the complete machine
     makes this frame. *)
| KFthen_ret (r : res)
  (* ^^ after an initialization (the result is an [Rtemps] without
     temporaries): the result [r]. Only the complete machine makes this
     frame, for the result object of a builtin function and for the object
     of a string literal. *)
| KFinit_const (cls : globname) (p : ptr)
  (* ^^ after the initialization of a <<const>> object of class type: the
     object becomes constant. Only the complete machine makes this frame. *)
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
  (* ^^ after the object of a member call, or after an explicit cast to a
     reference ([align_frames]): the pointer to the object must be a valid
     reference to an object of type [ty] *)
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
| KFdmember (cls : globname) (p : ptr) (flds : list dtor_item)
  (* ^^ after the call of the destructor of a class field or of a base
     ([wpd_members], [wpd_bases]): the deallocation of the result, then the
     other subobjects [flds]. The storage of the subobject stays: the
     program gives it back as [tblockR] ([wp_destructor]), and
     [Aclose_struct] takes it. *)
| KFdelete (tu : translation_unit) (global : bool) (fn : obj_name) (ty : type)
  (* ^^ after the operand of a delete-expression for an object of type [ty]:
     the destruction of the object, then the call of the deallocation
     function; or only the call of a destroying operator delete. [global] and [fn] are those of [Edelete]. Only the complete
     machine makes this frame. *)
| KFnew_bound (tu : translation_unit) (ρ : region) (new_fn : name * type)
    (es : list Expr) (alloc pa : bool) (aty : type) (oinit : option Expr)
  (* ^^ after the bound of a new-expression for an array with elements of
     type [aty]: the arguments and the call of the allocation function,
     then [KFnew_arr]. [alloc]: the allocation function allocates storage
     ([new_form.Allocating]). Only the complete machine makes this frame. *)
| KFnew_arr (tu : translation_unit) (ρ : region) (arr : type) (ov : N) (alloc : bool)
    (oinit : option Expr) (free : FreeTemps.t)
  (* ^^ after the call of the allocation function for an array of type
     [arr]: the creation of the array in the storage, [ov] bytes after its
     start ([Anew]), then its initialization; [free] are the temporaries of
     the bound. [alloc] is as in [KFnew_bound]. Only the complete machine makes this frame. *)
| KFdelete_arr (tu : translation_unit) (global : bool) (fn : obj_name) (ety : type)
  (* ^^ after the operand of a delete-expression for an array with elements
     of type [ety]: the destruction of the elements, then the call of the
     deallocation function. Only the complete machine makes this frame. *)
| KFdealloc (tu : translation_unit) (r : res)
  (* ^^ after the call of a deallocation function for a delete-expression:
     the destruction of the temporaries of the call, then the result [r].
     Only the complete machine makes this frame. *)
| KFdtor_union (cls : globname) (p : ptr)
  (* ^^ after the body of the destructor of the union [cls] for the object
     at [p]: the end of the union object ([Aclose_union]), then the result.
     Only the complete machine makes this frame. *)
| KFbindings (tu : translation_unit) (ρ : region) (ds : list BindingDecl)
  (* ^^ after the declaration of the object of a structured binding
     declaration: the bindings [ds]. The region of the result is [ρ] with
     the bindings. Only the complete machine makes this frame and the next
     three. *)
| KFbvar (tu : translation_unit) (ρi : region) (x : localname) (ds : list BindingDecl)
    (ρ : region) (free : FreeTemps.t)
  (* ^^ after the declaration of the variable [x] of a binding ([Bvar]) *)
| KFbbind (tu : translation_unit) (ρi : region) (x : localname) (ds : list BindingDecl)
    (ρ : region) (free : FreeTemps.t)
  (* ^^ after the glvalue of a binding ([Bbind]): [x] is a name for it *)
| KFstatic (nm : name) (ρ : region)
  (* ^^ after the initialization of the variable [nm] with static storage
     duration and block scope: the variable is initialized *)
| KFlabels (tu : translation_unit) (ρ : region) (ls : list ident) (ss : list Stmt)
  (* ^^ under the statements [ss] of a block or of the body of a <<switch>>
     that have the labels [ls]: a <<goto>> to one of these labels from the
     statements that follow, or from a statement in them, runs
     <<goto l; ss>> ([Kpast] and [Kcase] of the logic) *)
| KFvb_inits (tu : translation_unit) (ρ : region) (items : list (globname * ptr * Expr))
  (* ^^ after the initialization of one virtual base: its temporaries, then
     the other virtual bases. Only the complete machine makes this frame
     and the next four. *)
| KFvb_call (tu : translation_unit) (cls : globname) (fty : type) (cnd : obj_name)
    (this : ptr) (ps : list ptr) (ifree free : FreeTemps.t)
  (* ^^ after the initialization of the virtual bases of a complete
     object: the virtual bases get their own identity, then the call of
     the constructor on the non-virtual part *)
| KFvb_enter (cls : globname) (p : ptr)
  (* ^^ after the constructor of a complete object with virtual bases: the
     virtual bases are settled for the class ([wp_enter_vbases]) *)
| KFvbcast (derived vb : globname) (ty : type) (isptr : bool)
  (* ^^ after the operand of a conversion to the virtual base [vb]
     ([Cderived2vbase]): the location of the virtual base from the memory *)
| KFptr2int (sz : int_rank.t) (sgn : signed)
  (* ^^ after the operand of a conversion of a pointer to an integer type
     ([wp_operand_ptr2int]): the address of the pointer. Only the complete
     machine makes this frame and the next two. *)
| KFarrloop_src (tu : translation_unit) (ρ : region) (oname level : N) (ety : type)
    (trg : ptr) (sz : N) (init : Expr)
  (* ^^ after the source of [Earrayloop_init]: the index variable, then the
     elements of the array at [trg] *)
| KFarrloop (tu : translation_unit) (ρ : region) (ety : type) (trg : ptr) (init : Expr)
    (idxp : ptr) (ixs : list N) (free : FreeTemps.t)
  (* ^^ after one element of [Earrayloop_init]: its temporaries, then the
     other elements *)
| KFvdtor (cls : globname) (p : ptr)
  (* ^^ after the body of the destructor of the class [cls] with virtual
     bases for the object at [p]: the end of the non-virtual part *)
| KFvdtor_ret (tu : translation_unit) (cls : globname) (p : ptr) (vbs : list globname).
  (* ^^ after the call of a destructor for a part of the complete object of
     class [cls] at [p]: the deallocation of the result, then the virtual
     bases [vbs] *)

Definition cfg : Type := focus * list frame.

(** ** Actions *)

Section with_mem.
  Context {MM : MachineMem} {CF : MachineVariant}.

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
  - [Aabandon p c']: the end of the storage at [p] of a complete object
    whose initialization an exception stopped ([mem_abandon]), then [c'].
  - [Akeep_obj ty p c']: the machine keeps the storage of the object at [p]
    again ([mem_keep_obj]), then [c'].
    Only the complete machine makes this step.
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
  - [Aalloc_storage ak n k]: the allocation of [n] bytes of storage at some
    [p] ([mem_alloc_storage]), then [k p]. The allocation can also fail;
    then the machine loops. Only the complete machine gives this action.
  - [Afree_storage ak osz p c']: the end of the storage at [p]
    ([mem_free_storage]), then [c']. Only the complete machine gives this
    action.
  - [Aend_new md ty p k]: the check and the change of the record of the object
    at [p] that a new-expression created with the type [ty] ([mem_end_new]),
    then [k ps] for its storage [ps]. The object does not end. Only the
    complete machine gives this action.
  - [Aopen_union cls oi p c'], [Aclose_union cls p c'], [Acopy_union cls src
    dst c']: the start, the end and the copy of an object of the union
    [cls] ([mem_open_union], [mem_close_union], [mem_copy_union]), then
    [c']. Only the complete machine gives these actions.
  - [Avbases cls p k]: the machine picks the locations of the virtual bases
    of the complete object of class [cls] at [p] ([mem_vbases]), then [k]
    of the locations. [Avb_ident enter cls p c']: the change of the
    identity of these virtual bases ([mem_vb_identity]), then [c']. Only
    the complete machine gives these actions.
  - [Amem_fn f vs k]: the call of the function [f] of the C library on the
    bytes of objects with the arguments [vs] ([mem_fn_run]), then [k] of
    the result. Only the complete machine gives this action.
  - [Astatic_set nm st c']: the change of the initialization state of the
    variable [nm] ([mem_static_set]), then [c']. Only the complete machine
    gives this action.
  - [Aassume φ c]: a step to [c] if [φ] holds, and a loop if not. This is
    for the properties that hold for each well-typed AST.
  - [Acheck φ c]: a step to [c] if [φ] holds, and a step to a configuration
    that stops ([Funsupported]) if not. This is [Aassume] for the complete
    machine ([Atyped]). The incomplete machine does not give this action.
  - [Aloop]: a loop.
  - [Aunsupported]: no step. The complete machine does not model this
    behavior yet. This is not undefined behavior. The incomplete machine does not
    give this action ([Agap]).
  - [Astuck]: no step. This is undefined behavior.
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
  | Aabandon (p : ptr) (c' : cfg)
  | Akeep_obj (ty : type) (p : ptr) (c' : cfg)
  | Aopen_struct (cls : globname) (p : ptr) (c' : cfg)
  | Aclose_struct (cls : globname) (p : ptr) (c' : cfg)
  | Aident (op : ident_op) (cls : globname) (p : ptr) (c' : cfg)
  | Aatom (ty : type) (op : atom_op) (k : val -> cfg)
  | Abf_store (p : ptr) (cls : globname) (run f : ident) (z : Z) (c' : cfg)
  | Anew (ty : type) (ps : ptr) (k : ptr -> cfg)
  | Aalloc_storage (ak : alloc_kind) (n : N) (k : ptr -> cfg)
  | Afree_storage (ak : alloc_kind) (osz : option N) (p : ptr) (c' : cfg)
  | Aend_new (md : end_new_mode) (ty : type) (p : ptr) (k : ptr -> cfg)
  | Aopen_union (cls : globname) (oi : option nat) (p : ptr) (c' : cfg)
  | Aclose_union (cls : globname) (p : ptr) (c' : cfg)
  | Acopy_union (cls : globname) (src dst : ptr) (c' : cfg)
  | Astatic_set (nm : name) (st : static_state) (c' : cfg)
  | Amem_fn (f : mem_fn) (vs : list val) (k : val -> cfg)
  | Avbases (cls : globname) (p : ptr) (k : list (globname * ptr) -> cfg)
  | Avb_ident (enter : bool) (cls : globname) (p : ptr) (c' : cfg)
  | Ava (op : va_op) (k : val -> cfg)
  | Aassume (φ : Prop) (c : cfg)
  | Acheck (φ : Prop) (c : cfg)
  | Aloop
  | Aunsupported
  | Astuck
  | Avalue.

  (** *** The differences between the two variants

      Each difference between the incomplete machine and the complete machine
      is one of these definitions. With [complete = false], each of them
      reduces to the loop (or to the alternative with a loop) of the
      incomplete machine. *)

  (** A gap that no variant models. The incomplete machine loops. The
      complete machine stops. To model the gap, replace [Agap] with
      [Adiff a], where [a] is the C++ behavior. *)
  Definition Agap : action :=
    if complete then Aunsupported else Aloop.

  (** [Agap] for the target of a step. *)
  Definition Fgap : focus :=
    if complete then Funsupported else Floop.

  Definition is_throw (e : Expr) : bool :=
    match e with
    | Ethrow _ _ _ | Erethrow => true
    | _ => false
    end.

  (** *** The frames of exceptions

      The complete machine has frames that only the unwinding uses. Each
      other result goes through them. *)

  (** A <<noexcept>> function: an exception that leaves it calls
      <<std::terminate>>. The machine does not model an exception that leaves
      a function with an unknown exception specification, for example the
      dynamic one <<throw(int)>> (before C++17). *)
  Definition noexcept_frames (o : ObjValue) (K : list frame) : list frame :=
    if complete then
      match can_throw o with
      | exception_spec.NoThrow => KFnoexcept :: K
      | exception_spec.Unknown => KFno_unwind :: K
      | exception_spec.MayThrow => K
      end
    else K.

  Definition try_frames (tu : translation_unit) (ρ : region)
      (hs : list (Handler_ type Expr Stmt)) (K : list frame) : list frame :=
    if complete then KFtry tu ρ false hs :: K else K.

  (** A constructor or a destructor whose body [s] is a function-try-block:
      the handlers are also for the exceptions of the initializers and of the
      destruction of the subobjects ([except.pre]/4). So the machine takes
      the body out of the statement ([cdtor_body]) and puts the frame of the
      handlers under the whole construction or destruction
      ([cdtor_try]). *)
  Definition cdtor_body (s : Stmt) : Stmt :=
    if complete then
      match s with
      | Stry true s _ => s
      | _ => s
      end
    else s.
  Definition cdtor_try (tu : translation_unit) (ρ : region) (s : Stmt) (K : list frame) :
      list frame :=
    if complete then
      match s with
      | Stry true _ hs => KFtry tu ρ true hs :: K
      | _ => K
      end
    else K.

  (** The machine does not model the function-try-block of the destructor of
      a class with virtual bases. *)
  Definition no_fn_try (s : Stmt) : Stmt :=
    match s with
    | Stry true _ _ => Sunsupported "a function-try-block of this destructor"%pstring
    | _ => s
    end.

  Definition ctor_frames (cls : globname) (p : ptr) (K : list frame) : list frame :=
    if complete then KFctor cls p :: K else K.

  (** No temporaries. *)
  Fixpoint is_id (f : FreeTemps.t) : bool :=
    match f with
    | FreeTemps.id => true
    | FreeTemps.seq f g | FreeTemps.par f g => is_id f && is_id g
    | _ => false
    end.

  (** The start of the initialization of the element [cur] of an array or of
      an aggregate. [free] are the temporaries of the finished elements: the
      first element puts them in the frame; the frame has the later ones
      ([parts_done]). *)
  Definition parts_start (tu : translation_unit) (arr : bool) (cur : ptr * type)
      (free : FreeTemps.t) (K : list frame) : list frame :=
    if complete then
      match K with
      | KFparts tu' arr' ps None :: K => KFparts tu' arr' ps (Some cur) :: K
      | _ => KFparts tu arr [PTfree free] (Some cur) :: K
      end
    else K.

  (** The end of the initialization of the current element, with the
      temporaries [free]. They exist before the element is complete, so the
      element is destroyed first ([except.ctor]/3). *)
  Definition parts_done (free : FreeTemps.t) (K : list frame) : list frame :=
    if complete then
      match K with
      | KFparts tu arr ps (Some c) :: K =>
          KFparts tu arr (PTobj c.1 c.2 :: PTfree free :: ps) None :: K
      | _ => K
      end
    else K.

  Definition new_frames (tu : translation_unit) (cleanup : option (new_cleanup.t name type))
      (nargs : nat) (K : list frame) : list frame :=
    if complete then KFnew_guard tu cleanup nargs None :: K else K.

  (** The allocation function of a new-expression gave the storage at [ps]. *)
  Definition new_storage (ak : alloc_kind) (ps : ptr) (sz : option N)
      (obj : type * ptr) (K : list frame) :
      list frame :=
    if complete then
      match K with
      | KFnew_guard tu c nargs _ :: K =>
          KFnew_guard tu c nargs ((fun n => (ak, ps, n, obj)) <$> sz) :: K
      | _ => K
      end
    else K.

  (** The frames [K] under the statements [s :: ss] of a block, with the frame
      of the labels in [s], if [s] has labels ([KFlabels]). *)
  Definition label_frames (tu : translation_unit) (ρ : region) (s : Stmt) (ss : list Stmt)
      (K : list frame) : list frame :=
    match goto_targets s with
    | nil => K
    | ls => KFlabels tu ρ ls (s :: ss) :: K
    end.

  (** The frames [K] under the body [b] of a <<switch>> that runs from a
      <<case>>, with the frame of the labels in [b] ([Kcase] of the logic): a
      jump back to a label before that <<case>> runs [b] from the label. *)
  Definition switch_frames (tu : translation_unit) (ρ : region) (b : list Stmt)
      (K : list frame) : list frame :=
    KFswitch_body ::
      match goto_targets (Sseq b) with
      | nil => K
      | ls => KFlabels tu ρ ls b :: KFswitch_body :: K
      end.

  (** The glvalue [e] without the implicit casts between types that can differ
      in the alignment of a typedef ([Trealigned]). *)
  Fixpoint under_noop (e : Expr) : Expr :=
    match e with
    | Ecast (Cnoop (Tref _ | Trv_ref _)) e => under_noop e
    | _ => e
    end.

  (** An explicit cast of a glvalue to a reference ([wp_lval_cast_noop]): [e]
      is the operand of the [Eexplicit_cast]. If a typedef changes the
      alignment of one of the two types ([Trealigned]), the complete machine
      checks that the object has the alignment of the new type ([KFthis],
      [mem_ref]). cpp2v prints the same cast without an [Eexplicit_cast] where
      the program does not write one: before the binding of a reference, which
      has its own check ([KFinit_ref]), and where the program only reads the
      object, for example in an operand of a conditional expression. The
      machine does not check these. The frame [KFcast_ref] marks the cast for
      [ext_early]. *)
  Definition align_frames (e : Expr) (K : list frame) : list frame :=
    if complete then
      match e with
      | Ecast (Cnoop (Tref t | Trv_ref t)) e' =>
          match realigned_head t , realigned_head (type_of (under_noop e')) with
          | None , None => KFcast_ref :: K
          | _ , _ => KFthis (erase_qualifiers t) :: KFcast_ref :: K
          end
      | _ => KFcast_ref :: K
      end
    else K.

  (** The configuration after a jump to the label [l] in the statement [s],
      where [l] is in [goto_targets s] ([wp_enter] of the logic,
      [stmt.goto]): the statement with the label, over the frames that the
      statements around it have when control comes to it in sequence. So the
      test and the increment of a loop and the end of a <<switch>> run after
      it as they do in C++. The machine evaluates no condition, and no init
      statement, on the way in.

      A jump into a block is the jump forward <<goto l;>> in front of the
      statements of the block ([jump_block]). *)
  Fixpoint enter_stmt (tu : translation_unit) (ρ : region) (l : ident) (s : Stmt)
      (K : list frame) {struct s} : cfg :=
    match s with
    | Slabeled l' s' =>
        if bool_decide (l = l') then (Fexec tu ρ s, K) else enter_stmt tu ρ l s' K
    | Sattr _ s' => enter_stmt tu ρ l s' K
    | Sseq ss => (Fexec tu ρ (Sseq (Sgoto l :: ss)), K)
    | Sif _ None _ thn els =>
        if is_label l (goto_targets thn) then enter_stmt tu ρ l thn K
        else enter_stmt tu ρ l els K
    | Swhile None _ body => enter_stmt tu ρ l body (KFloop tu ρ s :: K)
    | Sdo body test => enter_stmt tu ρ l body (KFdo tu ρ test :: KFloop tu ρ s :: K)
    | Sfor _ None test incr body =>
        enter_stmt tu ρ l body
          (KFfor tu ρ incr :: KFloop tu ρ (Sfor None None test incr body) :: K)
    | Sswitch _ None _ body => enter_stmt tu ρ l body (KFswitch_body :: K)
    | _ => (Fgap, K)
    end.

  (** The configuration after a jump to the label [l] in the statements [ss]
      of a block ([jump_to] of the logic):

      - to a statement of the block with the label;
      - into a statement with a nested label ([enter_stmt]);
      - past a declaration statement, if each variable has no initializer
        ([stmt.dcl]/2): the machine makes the variables, and the jump goes on
        in their scope.

      The jump gives a statement that it goes past the frame of its labels,
      as if the statement had been run. *)
  Fixpoint jump_block (tu : translation_unit) (ρ : region) (l : ident) (ss : list Stmt)
      (K : list frame) {struct ss} : option cfg :=
    match ss with
    | nil => None
    | s :: ss' =>
        if is_label l (head_labels s) then Some (Fexec tu ρ (Sseq ss), K)
        else
          let K := label_frames tu ρ s ss' K in
          match stmt_decl s with
          | Some ds =>
              if forallb vardecl_no_init ds && is_label l (block_goto_targets ss')
              then Some (Fexec tu ρ (Sseq (Sdecl ds :: Sgoto l :: ss')), K)
              else None
          | None =>
              if is_label l (inner_goto_targets s)
              then Some (enter_stmt tu ρ l s (KFseq tu ρ ss' :: K))
              else jump_block tu ρ l ss' K
          end
    end.

  (** A <<goto>> to the label [l] under the frames [K] finds its target in the
      running function. If not, the target is one that the machine does not
      model: a <<goto>> of a well-formed program always has its label in the
      same function. The frames of the caller are directly under a handler of
      the function-try-block of a destructor ([cdtor_try]). *)
  Fixpoint goto_found (l : ident) (K : list frame) : bool :=
    match K with
    | nil | KFcall _ _ :: _ | KFdtor _ _ :: _ | KFdtor_union _ _ :: _ | KFvdtor _ _ :: _
    | KFhandler _ _ _ true :: _ => false
    | KFseq tu ρ ss :: K =>
        (if jump_block tu ρ l ss nil is Some _ then true else false) || goto_found l K
    | KFlabels _ _ ls _ :: K => is_label l ls || goto_found l K
    | _ :: K => goto_found l K
    end.

  (** A gap that the complete machine models: it does [a]. The incomplete
      machine loops, because the logic has no sound rule for this behavior.
      To remove the difference, give the logic that rule, prove it for [a],
      and replace [Adiff a] with [a]. *)
  Definition Adiff (a : action) : action :=
    if complete then a else Aloop.

  (** [Adiff] for the target of a step. *)
  Definition Fdiff (f : focus) : focus :=
    if complete then f else Floop.

  (** A step to [c] under the property [φ], which holds for each well-typed
      AST. If [φ] does not hold, the incomplete machine loops ([Aassume]),
      and the complete machine stops ([Funsupported]). *)
  Definition Atyped (φ : Prop) (c : cfg) : action :=
    if complete then Acheck φ c else Aassume φ c.

  (** [P], and for the incomplete machine also [Q]. [Q] is a loop that is an
      alternative of the step [P]: the memory decides if [P] has a step, and
      the incomplete machine does not support the case that it has none. The
      complete machine has only [P]: no step of [P] means no step. *)
  Definition or_incomplete (P Q : Prop) : Prop :=
    if complete then P else P \/ Q.

  (** The temporaries of a result. *)
  Definition res_free (r : res) : FreeTemps.t :=
    match r with
    | Rval _ free | Rloc _ free | Rtemps free | Renv _ free | Rbf _ _ free => free
    | _ => 1
    end.

  (** The region [ρ] with the return type [ty]. *)
  Fixpoint region_ret (ty : type) (ρ : region) : region :=
    match ρ with
    | Remp this va _ => Remp this va ty
    | Rbind x p ρ => Rbind x p (region_ret ty ρ)
    end.

  (** The last statement of a statement expression with a value, as a
      <<return>> of that value: an expression statement, also with
      attributes. *)
  Fixpoint stmt_value (s : Stmt) : option Stmt :=
    match s with
    | Sexpr e => Some (Sreturn (Some e))
    | Sattr _ s => stmt_value s
    | _ => None
    end.

  (** The statement [s] has no statement that can leave it: no <<return>>,
      no <<goto>>, no label, no <<break>> out of a loop or <<switch>>
      ([brk] is [true] in one), and no <<continue>> out of a loop ([cont] is
      [true] in one). *)
  Fixpoint stmt_stays (brk cont : bool) (s : Stmt) : bool :=
    match s with
    | Sseq ss => forallb (stmt_stays brk cont) ss
    | Sif _ _ _ a b | Sif_consteval a b => stmt_stays brk cont a && stmt_stays brk cont b
    | Swhile _ _ s | Sfor _ _ _ _ s | Sdo s _ => stmt_stays true true s
    | Sswitch _ _ _ s => stmt_stays true cont s
    | Sattr _ s => stmt_stays brk cont s
    | Stry _ s hs =>
        stmt_stays brk cont s &&
        forallb (fun h => stmt_stays brk cont (Handler.body h)) hs
    | Sbreak => brk
    | Scontinue => cont
    | Sreturn _ | Sreturn_nrvo _ _ | Sgoto _ | Slabeled _ _ => false
    | _ => true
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


  (** The type [t] without the alignments of typedefs ([Trealigned]) at the
      head, in the elements of arrays, and in the types that [t] points or
      refers to. The alignments in the types of functions and in the classes
      of member pointers stay: a function relies on the alignment of a
      parameter of reference type. *)
  Fixpoint unalign (t : type) : type :=
    match t with
    | Trealigned _ t => unalign t
    | Tqualified q t => Tqualified q (unalign t)
    | Tptr t => Tptr (unalign t)
    | Tref t => Tref (unalign t)
    | Trv_ref t => Trv_ref (unalign t)
    | Tarray t n => Tarray (unalign t) n
    | Tincomplete_array t => Tincomplete_array (unalign t)
    | Tmember_pointer c t => Tmember_pointer c (unalign t)
    | _ => t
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
    | VCo , Eoffsetof _ _ ty => ty_eq (type_of e) ty && nonptr_prim_type ty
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
    | VCo , Eopaque_ref n t =>
        ty_eq (type_of e) (type_of (Ecast Cl2r (Evar (localname.opaque n) t)))
    | VCl , Evar _ ty =>
        match drop_qualifiers ty with
        | Tref rty | Trv_ref rty => ty_eq (type_of e) rty
        | _ => ty_eq (type_of e) ty
        end
    | VCl , Eglobal x ty =>
        (* cpp2v can give one name to different objects if a part of the name
           is not supported ([has_unsupportedN]), for example to the members
           of anonymous unions. *)
        (if complete then negb (has_unsupportedN x) else true) &&
        match drop_qualifiers ty with
        | Tref rty | Trv_ref rty => ty_eq (type_of e) rty
        | _ => ty_eq (type_of e) ty
        end
    | VCo , Eaddrof e' => ty_eq (type_of e) (Tptr (type_of e'))
    | VCo , Ecast (Cnoop t) e' =>
        ty_eq (type_of e) t &&
        (if complete
         then
           (* A value has no alignment, and a type that a value points to can
              have another alignment. The machine does not check the alignment
              of a converted pointer: only its use needs it ([KFderef]). *)
           ty_eq t (type_of e') || ty_eq (unalign t) (unalign (type_of e'))
         else ty_eq t (type_of e'))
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
    (* In the complete machine, an arm can be a throw-expression
       ([expr.cond]/2). *)
    | _ , Eif _ th el _ | _ , Eif2 _ _ _ th el _ =>
        (if complete then is_throw th || ty_eq (type_of e) (type_of th)
         else ty_eq (type_of e) (type_of th)) &&
        (if complete then is_throw el || ty_eq (type_of e) (type_of el)
         else ty_eq (type_of e) (type_of el))
    | VCl , Ematerialize_temp e' _ | VCx , Ematerialize_temp e' _ =>
        ty_eq (type_of e) (type_of e')
    (* The step to the other alternatives compares the next two types. *)
    | _ , Echoice (_ :: e' :: _) => ty_eq (type_of e) (type_of e')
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

  (** The type at which the machine stores an argument object or a result
      object of the declared type [t] ([plan_arg], [KFrecv]). *)
  Definition obj_type (t : type) : type :=
    match ref_type t with
    | Some (t', _) => Tref (erase_qualifiers t')
    | None => erase_qualifiers t
    end.

  (** The value of a code unit of a string literal at the character type
      [ct], and the code units of an array of [sz] elements that a string
      literal with the code units [ls] initializes. These are [char_literal]
      and [fit_to_array] of [logic/expr.v]. The machine has its own
      definitions: those of the logic are in a module that has no body
      ([Declare Module]), and Rocq cannot extract a function that uses such a
      module. *)
  Definition m_char_literal (σ : genv) (ct : type) : option (N -> val) :=
    match ct with
    | Tchar_ _ => Some (fun n => Vchar n)
    | Tnum int_rank.Ichar Unsigned => Some (fun n => Vint (Z.of_N n))
    | Tnum int_rank.Ichar Signed =>
        let bits := bitsize.bitsN (int_rank.bitsize (genv_abi σ) int_rank.Ichar) in
        Some (fun n => Vint (of_char bits Unsigned bits Signed n))
    | _ => None
    end.

  Definition m_fit_to_array (sz : N) (ls : list N) : option (list N) :=
    if bool_decide (sz <= lengthN ls)%N then None
    else Some (ls ++ replicateN (sz - lengthN ls)%N 0%N).

  (** The parameter types that the machine supports: scalar types and
      reference types. *)
  Definition param_ok (t : type) : bool :=
    if scalar_type t is Some _ then true
    else if ref_type t is Some _ then true else false.

  (** The parameters of class type that the machine supports ([wp_arg]): an
      unqualified class [cls] whose destructor is not trivial in the running
      unit [tu]. Then the class is not trivially destructible in each unit
      that [tu] contains ([is_trivially_destructible]): there [cls] is
      unknown, incomplete, or the same <<struct>>. Thus the argument object
      is destroyed at the end of the full expression, as [wp_args] says for
      each smaller unit. The trivially destructible classes are not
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

  (** The parameters of class type that only the complete machine supports:
      the trivially destructible classes. The argument object is destroyed
      immediately after the call ([early_destroy] of [wp_args], and
      <https://eel.is/c++draft/expr.call#6>: the choice is
      implementation-defined). *)
  Definition triv_param (tu : translation_unit) (t : type) : bool :=
    match t with
    | Tnamed cls =>
        match tu.(types) !! cls with
        | Some (Gstruct st) => st.(s_trivially_destructible)
        | Some (Gunion u) => u.(u_trivially_destructible)
        | _ => false
        end
    | _ => false
    end.

  (** The other parameters of class type that only the complete machine
      supports: the unions and the classes with virtual bases that are not
      trivially destructible. As for [class_param], the argument object is
      destroyed at the end of the full expression. *)
  Definition nontriv_param (tu : translation_unit) (t : type) : bool :=
    match t with
    | Tnamed cls =>
        match tu.(types) !! cls with
        | Some (Gunion u) => negb u.(u_trivially_destructible)
        | Some (Gvstruct vs) => negb vs.(vs_struct).(s_trivially_destructible)
        | _ => false
        end
    | _ => false
    end.

  (** The parameter types of the calls of the complete machine. *)
  Definition param_ok_c (tu : translation_unit) (t : type) : bool :=
    param_ok_in tu t || triv_param tu t || nontriv_param tu t.

  (** The element type of an array type ([is_array_of]). *)
  Definition array_elem (aty : type) : option type :=
    match aty with
    | Tarray ety _ | Tincomplete_array ety | Tvariable_array ety _ => Some ety
    | _ => None
    end.

  (** An array type with qualifiers has the same meaning as the array type
      with these qualifiers on its elements ([basic.type.qualifier]/3): for
      example, [Qconst (Tarray Tint 2)], which cpp2v prints for a <<constexpr>>
      array or a <<const>> typedef of an array. [arr_norm] gives the second form.
      Only the complete machine uses it: the incomplete machine loops on the
      first form. *)
  Fixpoint arr_push (cv : type_qualifiers) (ty : type) : type :=
    match ty with
    | Tqualified q t => arr_push (merge_tq q cv) t
    | Tarray ety n => Tarray (arr_push cv ety) n
    | _ => tqualified cv ty
    end.
  Definition arr_norm (ty : type) : type :=
    if complete then
      match decompose_type ty with
      | (_, Tarray _ _) => arr_push QM ty
      | _ => ty
      end
    else ty.
  (** The type of the initializer list [aty] of an array of type [ty]. The
      object decides if its elements are <<const>>: for example, the list of the
      temporary in <<const A2 &a = A2{1, 2};>> has a type without <<const>>. *)
  Definition arr_init_type (ty aty : type) : type :=
    if complete then
      if bool_decide (erase_qualifiers ty = erase_qualifiers aty) then arr_norm ty
      else arr_norm aty
    else aty.
  Definition arr_norm_decl (d : VarDecl) : VarDecl :=
    if complete then
      match d with
      | Dvar x ty init => Dvar x (arr_norm ty) init
      | _ => d
      end
    else d.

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

  (** The classes that only the complete machine supports: [struct_fields],
      and fields of array type, of reference type, or of <<const>> class or
      array type. An array field has a positive length and elements of a type of
      [fld_ok_c]. *)
  Fixpoint fld_ok_c (ty : type) : bool :=
    match ty with
    | Tarray ety n => bool_decide (0 < n)%N && fld_ok_c ety
    | Tnamed _ | Tref _ | Trv_ref _ => true
    | Tqualified q t =>
        if scalar_type ty is Some _ then true else negb (q_volatile q) && fld_ok_c t
    | _ => if scalar_type ty is Some _ then true else false
    end.

  Definition struct_ok_c (st : Struct) : bool :=
    bool_decide (0 < st.(s_size))%N &&
    bool_decide (NoDup (mem_name <$> st.(s_fields))) &&
    bool_decide (NoDup (fst <$> st.(s_bases))) &&
    forallb (fun m => fld_ok_c m.(mem_type)) st.(s_fields).

  (** The class subobjects of an object of type [ty] at the offset [o], the
      last one first: the destructor of each one runs at the end of the
      object that contains them. [c]: the subobjects are <<const>>. *)
  Fixpoint dtor_subs_cv (σ : genv) (c : bool) (o : offset) (ty : type) : list dtor_item :=
    match ty with
    | Tnamed cls => (if c then [DImut o cls] else nil) ++ [DIsub o (FKclass cls)]
    | Tarray ety n =>
        flat_map
          (fun i => dtor_subs_cv σ c (o ,, o_sub σ (erase_qualifiers ety) (Z.of_N i)) ety)
          (rev (seqN 0 n))
    | Tqualified q t => dtor_subs_cv σ (c || q_const q) o t
    | _ => nil
    end.
  Definition dtor_subs (σ : genv) : offset -> type -> list dtor_item := dtor_subs_cv σ false.

  (** [dtor_items] for the classes of [struct_ok_c]. *)
  Definition dtor_items_c (σ : genv) (cls : globname) (st : Struct) : list dtor_item :=
    flat_map (fun m => dtor_subs σ (o_field σ (Field cls m.(mem_name))) m.(mem_type))
      (rev st.(s_fields)) ++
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

  (** The member [fld] of a union, with its number ([find_member]). *)
  Definition union_member (u : decl.Union) (fld : field_name.t) : option (nat * Member) :=
    list_find (fun m => bool_decide (m.(mem_name) = fld)) u.(u_fields).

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
      [semantics/values.v]). For them, the incomplete machine reads an
      indeterminate value without undefined behavior ([read_checked]). *)
  Definition init_checked (ty : type) : bool :=
    match drop_qualifiers ty with
    | Tptr _ | Tnullptr | Tref _ | Trv_ref _ | Tchar_ _ | Tbool | Tfloat_ _
    | Tnum _ _ => true
    | _ => false
    end.

  (** <<std::byte>>, also in the inline namespace <<__1>> of libc++. *)
  Definition is_std_byte (n : globname) : bool :=
    let std := Nglobal (Nid "std") in
    bool_decide (n = Nscoped std (Nid "byte")) ||
    bool_decide (n = Nscoped (Nscoped std (Nid "__1")) (Nid "byte")).

  (** [init_checked] for a read in an expression. The complete machine also
      checks the reads at a type with the alignment of a typedef, at an
      enumeration type and at the type of a pointer to member. The read of an
      indeterminate <<std::byte>> is not undefined behavior ([basic.indet]/2). *)
  Definition read_checked (ty : type) : bool :=
    if complete then
      let ty := unrealign_head ty in
      match drop_qualifiers ty with
      | Tenum n => negb (is_std_byte n)
      | Tmember_pointer _ _ => true
      | _ => init_checked ty
      end
    else init_checked ty.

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

  (** Where [float_value] computes [v_computed], the program can give
      [v_returned], of type [ty]: see [float_result] in [semantics/values.v]. *)
  Definition m_any_nan (σ : genv) (ty : type) (v_computed v_returned : val) : Prop :=
    float_result v_computed v_returned /\ has_type_prop (σ:=σ) v_returned ty.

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
      destructible. The argument objects of class type ([class_param]) are
      destroyed at the end of the full expression. *)
  Definition call_ifree (ts : list type) (ps : list ptr) : FreeTemps.t :=
    FreeTemps.seqs_rev (omap (fun '(t, p) =>
      if param_ok t then Some (FreeTemps.delete None t p) else None) (zip ts ps)).

  (** [call_ifree] for the variant: the complete machine also destroys the
      argument objects of [triv_param] immediately. *)
  Definition call_ifree_c (tu : translation_unit) (ts : list type) (ps : list ptr)
      : FreeTemps.t :=
    FreeTemps.seqs_rev (omap (fun '(t, p) =>
      if param_ok t || triv_param tu t then Some (FreeTemps.delete None t p) else None)
      (zip ts ps)).

  (** The parameters that the machine destroys when the function returns. The
      complete machine destroys the parameters whose destructor is not trivial
      at the end of the full-expression ([KFargcls]). The standard permits both
      times ([expr.call]); Clang and GCC do the same as the machine. So if such
      a destructor uses another parameter, that parameter does not exist. *)
  Definition call_ifree_v (tu : translation_unit) (ts : list type) (ps : list ptr)
      : FreeTemps.t :=
    if complete then call_ifree_c tu ts ps else call_ifree ts ps.

  (** The type <<va_list>> of the x86-64 ABI, as cpp2v prints it. *)
  Definition is_va_list (ty : type) : bool :=
    match drop_qualifiers ty with
    | Tarray (Tnamed (Nglobal (Nid s))) 1 => bool_decide (s = "__va_list_tag"%pstring)
    | _ => false
    end.

  (** The initializer that cpp2v prints for the declaration <<va_list ap;>>:
      a default constructor without effect. *)
  Definition va_default_init (e : Expr) : bool :=
    if e is Econstructor _ nil _ then true else false.

  (** The number of the running functions. A destructor is a function, but
      its frame is not [KFcall]. A statement expression is not a function
      ([KFstmt_expr]). During the initialization of the virtual
      bases, the number does not count the running constructor yet, and
      during the destruction of the members, it does not count the running
      destructor. *)
  Fixpoint call_depth (K : list frame) : nat :=
    match K with
    | nil => 0
    | KFcall _ _ :: KFcall_ret _ _ _ _ _ :: KFstmt_expr :: K => call_depth K
    | (KFcall _ _ | KFdtor _ _ | KFdtor_union _ _ | KFvdtor _ _) :: K => S (call_depth K)
    | _ :: K => call_depth K
    end.

  (** The call of a variadic function with the parameter types [ts] and the
      arguments [es] ([setup_args]): the items of the arguments, and the end
      of the call. *)
  Definition va_call (tu : translation_unit) (ts : list type) (es : list Expr)
      : option (list call_item * (call_fin -> call_fin)) :=
    let vts := (fun e => drop_qualifiers (type_of e)) <$> skipn (length ts) es in
    if bool_decide (length ts <= length es)%nat && forallb (param_ok_c tu) (ts ++ vts) then
      Some ((fun '(t, e) => CIarg t e) <$> combine (ts ++ vts) es, CallVa vts)
    else None.

  (** The builtin function <<va_start>>. *)
  Definition is_va_start (tu : translation_unit) (f : Expr) : bool :=
    match f with
    | Ecast (Cbuiltin2fun _) (Eglobal n _) =>
        match tu.(symbols) !! n with
        | Some (Ofunction f) =>
            match f.(f_body) with
            | Some (Builtin b) => bool_decide (b = "__builtin_va_start"%pstring)
            | _ => false
            end
        | _ => false
        end
    | _ => false
    end.

  (** The last parameter of a variadic function, for <<va_start>> before
      C++26: [Some true] if its type is a reference, or if an argument for
      the ellipsis would have another type ([expr.call], [conv.prom],
      [conv.fpprom], [conv.ptr]). Then the behavior of <<va_start>> is
      undefined ([cstdarg.syn]/1 of C++23). [None]: an enumeration type. The
      AST does not tell if the enumeration is scoped. *)
  Definition va_promoted (e : Expr) : option bool :=
    match (if e is Evar _ t then t else type_of e) with
    | Tref _ | Trv_ref _ => Some true
    | t =>
        match drop_qualifiers t with
        | Tbool | Tchar_ _ | Tnum (int_rank.Ichar | int_rank.Ishort) _
        | Tfloat_ float_type.Ffloat | Tnullptr => Some true
        | Tenum _ => None
        | _ => Some false
        end
    end.

  (** <<va_start>> in a function with the region [ρ]. The machine does not
      evaluate the second operand. *)
  Definition plan_va_start (tu : translation_unit) (ρ : region) (es : list Expr)
      (K : list frame) : action :=
    match es , get_va ρ with
    | ap :: last , Some va =>
        (* C++26 ignores the second argument ([cstdarg.syn]/1). *)
        match (if lang_version.le lang_version.Cpp26 (language_version tu) then Some false
               else if last is [last] then va_promoted last else None) with
        | Some true => Ava (VAstart 0 nullptr nullptr) (fun _ => (Fgap, K))
        | Some false => Atau (Feval VCo tu ρ ap, KFva_start va :: K)
        | None => Agap
        end
    | _ , _ => Agap
    end.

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
                else
                  (* The complete machine: also the parameters of [triv_param]. *)
                  Adiff
                    (if bool_decide (length ft.(ft_params) = length es) &&
                        forallb (param_ok_c tu) ft.(ft_params)
                     then
                       let items := CIfun f :: map (fun '(t, e) => CIarg t e)
                                                   (combine ft.(ft_params) es) in
                       Atau (Fargs (evaluation_order.order_of (language_version tu) OOCall)
                               tu ρ items nil (CallFin vc fty rty ft.(ft_params)), K)
                     else Agap)
            (* The complete machine: [va_call]. *)
            | Ar_Variadic =>
                Adiff
                  (if is_va_start tu f then plan_va_start tu ρ es K else
                   match va_call tu ft.(ft_params) es with
                   | Some (its, va) =>
                       Atau (Fargs (evaluation_order.order_of (language_version tu) OOCall)
                               tu ρ (CIfun f :: its) nil
                               (va (CallFin vc fty rty ft.(ft_params))), K)
                   | None => Agap
                   end)
            end
        | None => Agap
        end
    | None => Agap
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

  (** [plan_icall] for the complete machine ([param_ok_c]). *)
  Definition plan_icall_c (tu : translation_unit) (ρ : region) (f : Expr)
      (es : list Expr) (p : ptr) : option focus :=
    match unptr (type_of f) with
    | Some fty0 =>
        let fty := normalize_type fty0 in
        match as_function fty with
        | Some ft =>
            match ft.(ft_arity) with
            | Ar_Definite =>
                if bool_decide (length ft.(ft_params) = length es) &&
                   forallb (param_ok_c tu) ft.(ft_params)
                then
                  let items := CIfun f :: map (fun '(t, e) => CIarg t e)
                                              (combine ft.(ft_params) es) in
                  Some (Fargs (evaluation_order.order_of (language_version tu) OOCall)
                          tu ρ items nil (CallIFin fty p ft.(ft_params)))
                else None
            | Ar_Variadic =>
                match va_call tu ft.(ft_params) es with
                | Some (its, va) =>
                    Some (Fargs (evaluation_order.order_of (language_version tu) OOCall)
                            tu ρ (CIfun f :: its) nil (va (CallIFin fty p ft.(ft_params))))
                | None => None
                end
            end
        | None => None
        end
    | None => None
    end.

  (** *** Pointers to members

      Only the complete machine evaluates them: the logic has no rules for
      <<.*>>, <<->*>> and the calls through them, and it has no typing rule for
      the values [Vmember_ptr]. *)

  (** The static class of the object operand [e] of <<.*>> or of <<->*>>
      ([arrow]). *)
  Definition mptr_class (arrow : bool) (e : Expr) : option globname :=
    let t := drop_qualifiers (type_of e) in
    match (if arrow then drop_qualifiers <$> unptr t else Some t) with
    | Some (Tnamed cls) => Some cls
    | _ => None
    end.

  (** The operands of <<.*>> and <<->*>>: the object [e], then the pointer to
      member [pm]. The order is defined since C++17 ([expr.mptr.oper]/4). As
      for a member call, the object must be a valid reference ([CIobj]). *)
  Definition plan_mptr (tu : translation_unit) (ρ : region) (arrow : bool) (e pm : Expr)
      (o : op2) (K : list frame) : action :=
    plan2 (evaluation_order.order_of (language_version tu) OOArrowStar)
      (Farg tu ρ (CIobj arrow e)) (Feval VCo tu ρ pm) o K.

  (** The glvalue <<e.*pm>> or <<e->*pm>> of type [ty], for a pointer to data
      member [pm]. *)
  Definition plan_mptr_field (tu : translation_unit) (ρ : region) (o : BinOp) (e pm : Expr)
      (ty : type) (K : list frame) : action :=
    let go arrow :=
      match mptr_class arrow e with
      | Some cls => plan_mptr tu ρ arrow e pm (Omptr_field cls ty) K
      | None => Agap
      end in
    match o with
    | Bdotp => go false
    | Bdotip => go true
    | _ => Agap
    end.

  (** A call through the pointer to member function [pf], with the end [fin]
      ([CallPFin] or [CallPIFin]) for the type of the function and the types
      of its parameters. *)
  Definition plan_mptr_call (tu : translation_unit) (ρ : region) (arrow : bool)
      (obj pf : Expr) (es : list Expr) (fin : type -> list type -> call_fin)
      (K : list frame) : action :=
    match drop_qualifiers (type_of pf) with
    | Tmember_pointer _ fty0 =>
        let fty := normalize_type fty0 in
        let eo := evaluation_order.order_of (language_version tu) OOCall in
        match as_function fty with
        | Some ft =>
            match ft.(ft_arity) with
            | Ar_Definite =>
                if bool_decide (length ft.(ft_params) = length es) &&
                   forallb (param_ok_c tu) ft.(ft_params)
                then
                  Atau (Fargs eo tu ρ
                          (CImptr arrow obj pf ::
                           map (fun '(t, e) => CIarg t e) (combine ft.(ft_params) es))
                          nil (fin fty ft.(ft_params)), K)
                else Agap
            | Ar_Variadic =>
                match va_call tu ft.(ft_params) es with
                | Some (its, va) =>
                    Atau (Fargs eo tu ρ (CImptr arrow obj pf :: its) nil
                            (va (fin fty ft.(ft_params))), K)
                | None => Agap
                end
            end
        | None => Agap
        end
    | _ => Agap
    end.

  (** The null value of the type [ty] of a pointer to member: the value of
      the zero-initialization ([dcl.init.general]/6). *)
  Definition mptr_null (ty : type) : option val :=
    match drop_qualifiers (unrealign_head ty) with
    | Tmember_pointer c _ =>
        if drop_qualifiers (unrealign_head c) is Tnamed cls
        then Some (Vmember_ptr cls None) else None
    | _ => None
    end.

  (** [typeid_ok] for the type of a pointer to data member. *)
  Definition mptr_typeid_ok (ty : type) : bool :=
    match ty with
    | Tmember_pointer (Tnamed _ as cls) t => typeid_ok cls && typeid_ok (Tptr t)
    | _ => false
    end.

  (** The operation for a binary operator on operands of the type [t1]. *)
  Definition binop_op2 (tu : translation_unit) (o : BinOp) (t1 t2 t : type) : op2 :=
    if complete then
      match t1 , o with
      | Tmember_pointer _ _ , Beq => Omptr_eq false
      | Tmember_pointer _ _ , Bneq => Omptr_eq true
      | _ , _ => Obinop tu o t1 t2 t
      end
    else Obinop tu o t1 t2 t.

  (** The qualifiers of a member function, from its name. [None]: the name of
      a data member. *)
  Definition fn_quals (m : atomic_name) : option type_qualifiers :=
    match m with
    | Nfunction q _ _ | Nop q _ _ | Nop_conv q _ =>
        Some (function_qualifiers.to_type_qualifiers q)
    | _ => None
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
                    else
                      (* The complete machine: a trivially destructible
                         class. [call_ifree_c] destroys the object. *)
                      Adiff
                        (if triv_param tu ty then
                           Aalloc_obj (Tnamed cls) (fun p =>
                             (Finitialize tu ρ ty p e, KFargobj p :: K))
                         else if nontriv_param tu ty then
                           Aalloc_obj (Tnamed cls) (fun p =>
                             (Finitialize tu ρ ty p e, KFargcls ty p :: K))
                         else Agap)
                | _ => Agap
                end
            end
        end
    (* The object of a member call ([read_arrow]): a pointer operand
       ([arrow]) or a glvalue. *)
    | CIobj true e =>
        match unptr (drop_qualifiers (type_of e)) with
        | Some t => Atau (Feval VCo tu ρ e, KFthis (erase_qualifiers t) :: K)
        | None => Agap
        end
    | CIobj false e =>
        match glval_cat e with
        | Some vc => Atau (Feval vc tu ρ e, KFthis (erase_qualifiers (type_of e)) :: K)
        | None => Agap
        end
    (* The complete machine: the object and the pointer to member function. *)
    | CImptr arrow e pf =>
        Adiff
          (match mptr_class arrow e with
           | Some cls => plan_mptr tu ρ arrow e pf (Omptr_fun cls) K
           | None => Agap
           end)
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
                Atau (Fcall fty fp ps,
                      KFcall_ret tu vc rty
                        (call_ifree_v tu ts ps) (acc_free acc 1) :: K)
            | nil => Astuck
            end
        | CallMFin vc fty fp rty ts =>
            (* The first result is the object: the [this] argument. *)
            match acc_insert acc nil with
            | this :: ps =>
                Atau (Fcall fty fp (this :: ps),
                      KFcall_ret tu vc rty (call_ifree_v tu ts ps) (acc_free acc 1) :: K)
            | nil => Astuck
            end
        | CallGFin vc fty fp rty ts =>
            let ps := acc_insert acc nil in
            Atau (Fcall fty fp ps,
                  KFcall_ret tu vc rty
                    (call_ifree_v tu ts ps) (acc_free acc 1) :: K)
        | CallVFin vc tq cls fn fty rty ts =>
            match acc_insert acc nil with
            | this :: ps =>
                Atau (Fvcall tq cls fn fty this ps,
                      KFcall_ret tu vc rty (call_ifree_v tu ts ps) (acc_free acc 1) :: K)
            | nil => Astuck
            end
        | CallSFin vc fty fp rty ts =>
            (* The call does not get the object ([dispatch Static]). *)
            match acc_insert acc nil with
            | _ :: ps =>
                Atau (Fcall fty fp ps,
                      KFcall_ret tu vc rty
                        (call_ifree_v tu ts ps) (acc_free acc 1) :: K)
            | nil => Astuck
            end
        | CallVa vts fin =>
            (* The machine puts the variable arguments in one object
               ([varargsR]): its location is the last argument of the call
               ([wp_args]). They stay to the end of the full-expression, as
               temporary objects. *)
            let ps := acc_insert acc nil in
            let n := (length ps - length vts)%nat in
            let va := combine vts (skipn n ps) in
            Adiff
              (Ava (VAalloc va) (fun v =>
                 match v with
                 | Vptr q =>
                     (Fargs eo tu ρ nil
                        ((0%nat, q, FreeTemps.delete_va
                                      (filter (fun tp => ~~ (class_param tu tp.1 ||
                                                             nontriv_param tu tp.1)) va) q >*>
                                    acc_free acc 1) ::
                         ((fun p => (0%nat, p, FreeTemps.id)) <$> rev (firstn n ps))) fin, K)
                 | _ => (Fgap, K)
                 end))
        | CallCFin fty fp this ts =>
            (* A constructor returns a <<void>> object; the initialization
               gives only the temporaries ([KFdiscard]). *)
            let ps := acc_insert acc nil in
            Atau (Fcall fty fp (this :: ps),
                  KFcall_ret tu VCo Tvoid
                    (call_ifree_v tu ts ps) (acc_free acc 1) :: KFdiscard :: K)
        | CallIFin fty p ts =>
            match acc_insert acc nil with
            | fp :: ps =>
                Atau (Fcall fty fp ps,
                      KFinit_ret tu p
                        (call_ifree_v tu ts ps) (acc_free acc 1) :: K)
            | nil => Astuck
            end
        | CallMIFin fty fp p ts =>
            match acc_insert acc nil with
            | this :: ps =>
                Atau (Fcall fty fp (this :: ps),
                      KFinit_ret tu p (call_ifree_v tu ts ps) (acc_free acc 1) :: K)
            | nil => Astuck
            end
        | CallVIFin tq cls fn fty p ts =>
            match acc_insert acc nil with
            | this :: ps =>
                Atau (Fvcall tq cls fn fty this ps,
                      KFinit_ret tu p (call_ifree_v tu ts ps) (acc_free acc 1) :: K)
            | nil => Astuck
            end
        | CallSIFin fty fp p ts =>
            match acc_insert acc nil with
            | _ :: ps =>
                Atau (Fcall fty fp ps,
                      KFinit_ret tu p
                        (call_ifree_v tu ts ps) (acc_free acc 1) :: K)
            | nil => Astuck
            end
        | CallGIFin fty fp p ts =>
            let ps := acc_insert acc nil in
            Atau (Fcall fty fp ps,
                  KFinit_ret tu p
                    (call_ifree_v tu ts ps) (acc_free acc 1) :: K)
        | CallVbFin fty cnd this ts cls =>
            let ps := acc_insert acc nil in
            Atau (Fvctor tu cls cnd this ps,
                  KFvb_call tu cls fty cnd this ps
                    (call_ifree_v tu ts ps) (acc_free acc 1) :: K)
        (* [mptr_fin] replaces these ends. *)
        | CallPFin _ _ _ _ | CallPIFin _ _ _ => Agap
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
          else Agap
      | _, _, _ => Agap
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
        else Agap
    | _, _, _ => Agap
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
      | None => Agap
      end
    else
    match scalar_type (erase_qualifiers (type_of e)), promote_integral tu t with
    | Some (sty, _), Some ity =>
        if arith_type t && arith_type ity then
          Atau (Feval VCl tu ρ e, KFincdec tu o sty t ity pre :: K)
        else Agap
    | _, _ => Agap
    end.

  (** This follows [wp_lval_subscript] ([xv = false]) and
      [wp_xval_subscript] ([xv = true]). The base is evaluated in the mode of
      its value category ([subscript_scheme] and [wp_ptr]). *)
  Definition plan_esubscript (xv : bool) (tu : translation_unit) (ρ : region)
      (e i : Expr) (t : type) (K : list frame) : action :=
    let eo := evaluation_order.order_of (language_version tu) OOSubscript in
    match subscript_scheme e i with
    | Some (side, vc, _) =>
        if xv && bool_decide (vc <> Xvalue) then Agap
        else if side then
          plan2 eo (Feval (vcat_of vc) tu ρ e) (Feval VCo tu ρ i) (Osubscript true (type_of i) t) K
        else
          plan2 eo (Feval VCo tu ρ e) (Feval (vcat_of vc) tu ρ i) (Osubscript false (type_of e) t) K
    | None => Agap
    end.

  (** This follows [read_arrow]: the evaluation of the object of a member
      access, then the frame [fr]. *)
  Definition plan_arrow (arrow : bool) (tu : translation_unit) (ρ : region) (a : Expr)
      (fr : frame) (K : list frame) : action :=
    if arrow then
      match unptr (drop_qualifiers (type_of a)) with
      | Some _ => Atau (Feval VCo tu ρ a, fr :: K)
      | None => Agap
      end
    else
      match glval_cat a with
      | Some vc => Atau (Feval vc tu ρ a, fr :: K)
      | None => Agap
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
          else Agap
        else plan_arrow arrow tu ρ a (KFmember nm m ty) K
    | None => Agap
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
                else Agap
            | None => Agap
            end
        | None => Agap
        end
    | Ebf_glvalue e' =>
        match glval_cat e' with
        | Some vc => Atau (Feval vc tu ρ e', KFbf_glvalue :: K)
        | None =>
            (* The complete machine: a throw-expression ([expr.cond]/2). *)
            Adiff
              (match e' with
               | Ethrow _ _ _ | Erethrow => Atau (Feval VCo tu ρ e', KFbf_glvalue :: K)
               | _ => Agap
               end)
        end
    | Ebf_andclean e' => Atau (Fbf tu ρ e', KFclean tu :: K)
    | Ebf_comma e1 e2 => Atau (Fdiscard tu ρ e1, KFbf_comma tu ρ e2 :: K)
    | Ebf_if tst th el _ => Atau (Feval VCo tu ρ tst, KFbf_cond (type_of tst) tu ρ th el :: K)
    | Ebf_assign l r ty =>
        if bool_decide (erase_qualifiers (type_of r) = erase_qualifiers ty) then
          plan2 (evaluation_order.order_of (language_version tu) OOEqual)
            (Fbf tu ρ l) (Feval VCo tu ρ r) (Obf_assign (erase_qualifiers ty)) K
        else Agap
    | _ => Agap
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
        | _ => Agap
        end
    end.

  (** *** Temporaries whose lifetime a declaration extends

      [Eextended_temp e vc owner] makes a temporary object as
      [Ematerialize_temp e vc] does. The end of the full-expression does not
      destroy it ([class.temporary]/6): the temporary lives as long as the
      variable of the declaration whose initializer contains the expression.

      GCC destroys some of these temporaries at a different time
      (<https://github.com/SkyLabsAI/BRiCk/issues/875>). Where the tests show
      that, the machine has a choice between the two times ([ext_early],
      [ext_free]). *)

  (** The frames that are not in the initializer of a declaration: the
      search for the declaration of a temporary stops there. *)
  Definition ext_boundary (fr : frame) : bool :=
    match fr with
    | KFexpr _ | KFif _ _ _ _ _ | KFseq _ _ _ | KFdecl_block _ _ | KFscope _ _
    | KFloop _ _ _ | KFreturn _ _ | KFdo _ _ _ | KFfor _ _ _ | KFswitch _ _ _ _
    | KFcall _ _ | KFcallee _ _
    | KFtry _ _ _ _ | KFcatch _ _ | KFhandler _ _ _ _ => true
    | _ => false
    end.

  (** The destruction of a variable ([free]) and of the temporaries of its
      declaration ([ext]). C++ destroys the variable first
      ([class.temporary]/8). If the variable is an object, GCC destroys the
      temporaries first: both orders are possible. *)
  Definition ext_free (free ext : FreeTemps.t) : FreeTemps.t :=
    match free with
    | FreeTemps.delete _ qty _ =>
        if ref_type qty is Some _ then FreeTemps.seq free ext else FreeTemps.par free ext
    | _ => FreeTemps.seq free ext
    end.

  (** The frames [K] with the destruction [f] of a lifetime-extended
      temporary in the frame of the declaration whose initializer runs
      ([KFdecl]). The temporaries are destroyed in the reverse order of the end
      of their construction ([class.temporary]/8).

      The filler of an array runs one time for each element, under a
      [KFinit_clean]. C++ destroys the temporaries of a default argument there
      before the next element ([class.temporary]/5), and the compilers do not
      agree on an extended temporary: the machine does not model it. *)
  Fixpoint attach_ext (f : FreeTemps.t) (K : list frame) : option (list frame) :=
    match K with
    | nil => None
    | KFinit_clean _ :: (KFinitlist _ _ _ _ _ _ _ | KFeach _ _ _ _) :: _ => None
    | KFdecl tu ρ free :: K' => Some (KFdecl_ext tu ρ free f :: K')
    | KFdecl_ext tu ρ free ext :: K' => Some (KFdecl_ext tu ρ free (f >*> ext) :: K')
    | fr :: K' => if ext_boundary fr then None else cons fr <$> attach_ext f K'
    end.

  (** The place of a lifetime-extended temporary of type [ty] at [p] among the
      usual temporaries. The machine uses [FreeTemps.release] for it, which it
      makes for nothing else. At the end of a full-expression, it has no
      effect. In the unwinding of the initializer, the temporary is destroyed
      there ([plan_free], [ext_unwind]): it is younger than the
      temporaries that come after it in the list. *)
  Definition ext_mark (ty : type) (p : ptr) : FreeTemps.t := FreeTemps.release ty p 1%Qp.

  (** The temporaries that have a mark in the temporaries [f], or in the frames
      [gs] that destroy the remaining ones of a full-expression. *)
  Fixpoint ext_marks (f : FreeTemps.t) : list ptr :=
    match f with
    | FreeTemps.release _ p _ => [p]
    | FreeTemps.seq f g | FreeTemps.par f g => ext_marks f ++ ext_marks g
    | _ => nil
    end.
  Definition frames_marks (gs : list frame) : list ptr :=
    flat_map (fun fr => match fr with
                        | KFthen (Ffree _ f) | KFaddfree f => ext_marks f
                        | _ => nil
                        end) gs.

  (** The destructions in [ext] of the temporaries in [qs] ([b = true]) or of
      the other ones. *)
  Fixpoint ext_filter (b : bool) (qs : list ptr) (ext : FreeTemps.t) : FreeTemps.t :=
    match ext with
    | FreeTemps.seq f g => FreeTemps.seq (ext_filter b qs f) (ext_filter b qs g)
    | FreeTemps.delete _ _ p =>
        if Bool.eqb b (bool_decide (p ∈ qs)) then ext else FreeTemps.id
    | _ => ext
    end.

  (** The destructions [ext] without that of the temporary at [q], if it is
      there. *)
  Fixpoint ext_remove (q : ptr) (ext : FreeTemps.t) : option FreeTemps.t :=
    match ext with
    | FreeTemps.delete _ _ p => if bool_decide (p = q) then Some FreeTemps.id else None
    | FreeTemps.seq f ext =>
        match ext_remove q f with
        | Some _ => Some ext
        | None => FreeTemps.seq f <$> ext_remove q ext
        end
    | _ => None
    end.

  (** If [K] are the frames of the unwinding of an initializer and its
      declaration has the lifetime-extended temporary at [q]: [K] without it.
      [u]: the frame [KFunwind] is above [K]. *)
  Fixpoint ext_unwind (u : bool) (q : ptr) (K : list frame) : option (list frame) :=
    match K with
    | nil => None
    | KFdecl_ext tu ρ free ext :: K' =>
        if u then (fun ext => KFdecl_ext tu ρ free ext :: K') <$> ext_remove q ext else None
    | (KFunwind _ _ _ _ _ as fr) :: K' => cons fr <$> ext_unwind true q K'
    | fr :: K' => if ext_boundary fr then None else cons fr <$> ext_unwind u q K'
    end.

  (** If GCC can destroy the temporary under the frames [K] at the end of the
      full-expression:
      - the expression is in a comma expression or in a branch of a
        conditional expression that initializes an object ([KFinit_addfree]);
      - an explicit cast to a reference applies to it ([KFcast_ref]), and
        between the cast and the reference that the declaration binds there is
        an operation, for example a member access. [cast]: such a cast is
        above [K]. *)
  Fixpoint ext_early (cast : bool) (K : list frame) : bool :=
    match K with
    | nil | (KFdecl _ _ _ | KFdecl_ext _ _ _ _ | KFstatic _ _) :: _ => false
    | KFinit_addfree _ :: _ => true
    | KFcast_ref :: K => ext_early true K
    | KFinit_ref _ _ :: K => ext_early false K
    | (KFclean _ | KFthis _ | KFaddfree _) :: K => ext_early cast K
    | fr :: K => negb (ext_boundary fr) && (cast || ext_early cast K)
    end.

  (** [plan_temp] with the frame [KFext]. The machine does not model a
      temporary that belongs to a data member ([temp_owner.Member]): the
      compilers destroy it at different times. *)
  Definition plan_ext_temp (tu : translation_unit) (ρ : region) (e : Expr)
      (owner : temp_owner) (K : list frame) : action :=
    let qty := arr_norm (type_of e) in
    match owner with
    | temp_owner.Member => Agap
    | _ =>
        match scalar_type qty with
        | Some (ty, _) =>
            Aalloc ty (fun p =>
              (Finitialize tu ρ qty p e, KFext qty p owner :: K))
        | None =>
            match decompose_type qty with
            | (_, Tnamed cls) =>
                Aalloc_obj (Tnamed cls) (fun p =>
                  (Finitialize tu ρ qty p e, KFext qty p owner :: K))
            | (_, Tarray ety sz) =>
                if bool_decide (0 < sz)%N then
                  Aalloc_array (erase_qualifiers ety) sz (fun p =>
                    (Finitialize tu ρ qty p e, KFext qty p owner :: K))
                else Agap
            | _ => Agap
            end
        end
    end.

  (** A throw-expression ([expr.throw]): the exception object, its
      initialization, then the unwinding ([KFthrow]). The machine does not
      elide the copy of a local variable. *)
  Definition plan_throw (tu : translation_unit) (ρ : region) (ty : type) (init : Expr)
      (K : list frame) : action :=
    match scalar_type ty , drop_qualifiers ty with
    | Some (sty, _) , _ => Aalloc sty (fun p => (Finitialize tu ρ ty p init, KFthrow tu ty p :: K))
    | None , Tnamed cls =>
        Aalloc_obj (Tnamed cls) (fun p => (Finitialize tu ρ ty p init, KFthrow tu ty p :: K))
    | None , _ => Agap
    end.

  (** The translation unit [tu] is compiled with exceptions and with the code
      for the unwinding. With other compiler flags, an exception does not run
      the destructors and the handlers ([abi.unwind]), or it leaves a
      <<noexcept>> function without a call of <<std::terminate>>
      ([abi.exceptions]). The machine does not model these programs. *)
  Definition can_unwind (tu : translation_unit) : bool :=
    tu.(abi).(abi.exceptions) && tu.(abi).(abi.unwind).

  (** The currently handled exception ([except.handle]/8): the innermost
      active handler, also in the callers. A handler is active after the
      initialization of its parameter ([except.handle]/7): the frame [KFcatch]
      is on the frame of its handler until then ([plan_handlers]). But the
      parameter is complete when the temporaries of its initializer are
      destroyed ([KFret]). *)
  Fixpoint handled_exn (K : list frame) : option (translation_unit * type * ptr) :=
    match K with
    | nil => None
    | KFret (Renv _ _) :: KFcatch _ _ :: KFhandler tu ty p _ :: _
    | KFret (Rtemps _) :: (KFdecl _ _ _ | KFdecl_ext _ _ _ _) :: KFcatch _ _ ::
        KFhandler tu ty p _ :: _ =>
        Some (tu, ty, p)
    | KFcatch _ _ :: KFhandler _ _ _ _ :: K => handled_exn K
    | KFhandler tu ty p _ :: _ => Some (tu, ty, p)
    | _ :: K => handled_exn K
    end.

  (** The destruction of the exception object of type [ty] at [p] when a
      handler for it ends: none if another active handler in [K] has the same
      object. *)
  Definition exn_release (ty : type) (p : ptr) (K : list frame) : FreeTemps.t :=
    if existsb (fun fr => match fr with
                          | KFhandler _ _ q _ => bool_decide (p = q)
                          | _ => false
                          end) K
    then FreeTemps.id
    else FreeTemps.delete None ty p.

  (** <<throw;>>: the same exception object is thrown again. Without a
      currently handled exception, <<std::terminate>> ([expr.throw]/4). *)
  Definition plan_rethrow (K : list frame) : action :=
    match handled_exn K with
    | Some (tu, ty, p) => Atau (Funwind tu ty p false FreeTemps.id, K)
    | None => Atau (Fterminate, K)
    end.

  (** This follows [wp_cond2_common]: the evaluation of the common operand of
      [Eif2]. The frame [k] gets the location that [localname.opaque n]
      denotes. A glvalue operand is the object itself. A prvalue operand of
      value type goes into a temporary, as for [Ematerialize_temp]. Clang
      materializes a prvalue operand of class type before [Eif2] sees it. *)
  Definition plan_cond2_common (tu : translation_unit) (ρ : region)
      (common : Expr) (k : frame) (K : list frame) : action :=
    match glval_cat common with
    | Some vc => Atau (Feval vc tu ρ common, k :: K)
    | None =>
        if is_value_type (type_of common)
        then Atau (Feval VCx tu ρ (Ematerialize_temp common Xvalue), k :: K)
        else Agap
    end.

  (** This follows [wp_initialize] for a reference of type [Tref t]
      ([rv = false]: the initializer is a glvalue, [wp_glval]) or [Trv_ref t]
      ([rv = true]: [wp_xval]). A well-typed initializer has the referenced
      type. *)
  Definition plan_initref (tu : translation_unit) (ρ : region) (t : type) (rv : bool)
      (p : ptr) (e : Expr) (K : list frame) : action :=
    if ty_eq (type_of e) t then
      (* The complete machine: an rvalue reference to a function binds to an
         lvalue ([dcl.init.ref]/5). *)
      let fn_cat := if as_function t is Some _ then glval_cat e else Some VCx in
      match (if rv then if complete then fn_cat else Some VCx else glval_cat e) with
      | Some vc => Atau (Feval vc tu ρ e, KFinit_ref (erase_qualifiers t) p :: K)
      | None => Agap
      end
    else Agap.

  (** The location of the result object of the running function ([wp_return]
      lets the machine pick it): the object that the caller initializes with
      the call ([KFinit_ret], [wp_init_call]). The first [KFcall] frame is
      the end of the running function; the next frame is the frame of the
      caller. [None] if the caller does not initialize an object with the
      call. *)
  Fixpoint ret_slot (K : list frame) : option ptr :=
    match K with
    | KFcall _ _ :: KFinit_ret _ p _ _ :: _ => Some p
    | KFcall _ _ :: (KFnoexcept | KFno_unwind) :: KFinit_ret _ p _ _ :: _ => Some p
    | KFcall _ _ :: _ => None
    | _ :: K => ret_slot K
    | nil => None
    end.

  (** This follows [wp_return] for a result of class type: the machine
      initializes the result object at the location that the caller gives
      ([ret_slot]). No caller gives one in the first call of a run (the
      configuration of [call_adequacy]): the machine has a gap there. *)
  Definition plan_return_class (tu : translation_unit) (ρ : region) (rty : type)
      (e : Expr) (K : list frame) : action :=
    match decompose_type rty , ret_slot K with
    | (_, Tnamed _) , Some p => Atau (Finitialize tu ρ rty p e, KFreturn tu p :: K)
    | (_, Tnamed _) , None => Agap
    (* [return e;] in a function whose result type is a qualified <<void>>
       ([plan_return_other] has the case of <<void>>). The complete machine
       has the steps of <<void>>. *)
    | (_, Tvoid) , _ =>
        Adiff
          (Aalloc Tvoid (fun p => (Feval VCo tu ρ e, KFdiscard :: KFreturn tu p :: K)))
    (* A <<volatile>> scalar ([scalar_type]), or a type that is not the
       result type of a function. *)
    | (cv, _) , _ => Agap
    end.

  (** This follows [wp_return] for the results that are not scalars: a
      reference ([Finitref]), <<void>>, and class types
      ([plan_return_class]). The result object of type
      <<void>> holds no value: the machine discards the value of the operand
      ([wp_initialize]). The incomplete machine loops on a qualified
      <<void>> result type ([plan_return_class]). *)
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
              else
                (* The complete machine: also the parameters of [triv_param]. *)
                Adiff
                  (if bool_decide (length ft.(ft_params) = length es) &&
                      forallb (param_ok_c tu) ft.(ft_params)
                   then
                     let items := CIobj arrow obj :: map (fun '(t, e) => CIarg t e)
                                                          (combine ft.(ft_params) es) in
                     Atau (Fargs eo tu ρ items nil
                             (CallMFin vc (Tmember_func this_ty fty) fp rty ft.(ft_params)), K)
                   else Agap)
          | Ar_Variadic =>
              Adiff
                (match va_call tu ft.(ft_params) es with
                 | Some (its, va) =>
                     Atau (Fargs eo tu ρ (CIobj arrow obj :: its) nil
                             (va (CallMFin vc (Tmember_func this_ty fty) fp rty ft.(ft_params))), K)
                 | None => Agap
                 end)
          end
      | None => Agap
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
      | None => Agap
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
              else
                (* The complete machine: also the parameters of [triv_param]. *)
                Adiff
                  (if bool_decide (length ft.(ft_params) = length es) &&
                      forallb (param_ok_c tu) ft.(ft_params)
                   then
                     let items := CIobj arrow obj :: map (fun '(t, e) => CIarg t e)
                                                          (combine ft.(ft_params) es) in
                     Atau (Fargs eo tu ρ items nil (fin ft.(ft_params)), K)
                   else Agap)
          | Ar_Variadic =>
              Adiff
                (match va_call tu ft.(ft_params) es with
                 | Some (its, va) =>
                     Atau (Fargs eo tu ρ (CIobj arrow obj :: its) nil
                             (va (fin ft.(ft_params))), K)
                 | None => Agap
                 end)
          end
      | None => Agap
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
              (* The complete machine: the object expression is a conversion to a
                 virtual base; the conversion gives the object ([KFvbcast]). The
                 machine does not check the condition of [class.cdtor]/4
                 ([vbase_invoke]). *)
              | RVbase _ _ _, _ =>
                  Adiff
                    (match decompose_type (tqualified cv (Tnamed nm)) with
                     | (tq, Tnamed cls) =>
                         plan_mcall_fin tu ρ (evaluation_order.order_of (language_version tu) OOCall)
                           arrow obj (normalize_type fty0) es
                           (CallVFin vc tq cls fn (normalize_type fty0) rty) K
                     | _ => Agap
                     end)
              | _, _ => Agap
              end
          | Static =>
              plan_mcall_fin tu ρ (evaluation_order.order_of (language_version tu) OOCall)
                arrow obj (normalize_type fty0) es
                (CallSFin vc (normalize_type fty0) (_global (resolve:=σ) fn) rty) K
          | Direct => plan_emcall vc tu ρ arrow fn fty0 obj es rty K
          end
      | None => Agap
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
                  else
                    (* The complete machine: also the parameters of [triv_param]. *)
                    Adiff
                      (if bool_decide (length ft.(ft_params) = length es) &&
                          negb (bool_decide (es = nil)) &&
                          forallb (param_ok_c tu) ft.(ft_params)
                       then
                         Atau (Fargs eo tu ρ (map (fun '(t, e) => CIarg t e) (combine ft.(ft_params) es))
                                 nil (CallGFin vc fty (_global (resolve:=σ) fn) rty ft.(ft_params)), K)
                       else Agap)
              | Ar_Variadic =>
                  Adiff
                    (match va_call tu ft.(ft_params) es with
                     | Some (its, va) =>
                         Atau (Fargs eo tu ρ its nil
                                 (va (CallGFin vc fty (_global (resolve:=σ) fn) rty ft.(ft_params))), K)
                     | None => Agap
                     end)
              end
          | None => Agap
          end
      | operator_impl.MFunc fn Direct fty0 =>
          match es with
          | eobj :: es =>
              plan_mcall vc tu ρ eo false eobj (_global (resolve:=σ) fn) (type_of eobj)
                (normalize_type fty0) es rty K
          | nil => Agap
          end
      | operator_impl.MFunc fn Virtual fty0 =>
          match es with
          | eobj :: es =>
              match receiver_shape_of Virtual eobj, decompose_type (type_of eobj) with
              | RPlain, (tq, Tnamed cls) =>
                  plan_mcall_fin tu ρ eo false eobj (normalize_type fty0) es
                    (CallVFin vc tq cls fn (normalize_type fty0) rty) K
              (* The complete machine: the object expression is a conversion to a
                 virtual base; the conversion gives the object ([KFvbcast]). The
                 machine does not check the condition of [class.cdtor]/4
                 ([vbase_invoke]). *)
              | RVbase _ _ _, _ =>
                  Adiff
                    (match decompose_type (type_of eobj) with
                     | (tq, Tnamed cls) =>
                         plan_mcall_fin tu ρ eo false eobj (normalize_type fty0) es
                           (CallVFin vc tq cls fn (normalize_type fty0) rty) K
                     | _ => Agap
                     end)
              | _, _ => Agap
              end
          | nil => Agap
          end
      | operator_impl.MFunc _ _ _ => Agap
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
          if (if oinit is None then c else false) then Agap else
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
                  else
                    (* The complete machine: also the parameters of [triv_param]. *)
                    Adiff
                      (if bool_decide (length ft.(ft_params) = length es') &&
                          forallb (param_ok_c tu) ft.(ft_params)
                       then
                         Atau (Fargs evaluation_order.nd tu ρ
                                 (map (fun '(t, e) => CIarg t e) (combine ft.(ft_params) es')) nil
                                 (CallGFin VCo nfty (_global new_fn.1) (Tptr Tvoid) ft.(ft_params)),
                               KFnew tu ρ aty oinit :: K)
                       else Agap)
              | Ar_Variadic => Agap
              end
          | None => Agap
          end
      | _ , _ , _ =>
          (* The complete machine: an object of class type with an
             initializer. The initialization claims the storage of the new
             object, as for a local object. *)
          Adiff
            (match drop_qualifiers aty , size_of σ aty , align_of (σ:=σ) aty , oinit with
             | Tnamed _ , Some sz , Some al , Some _ =>
                 let nfty := normalize_type new_fn.2 in
                 match as_function nfty with
                 | Some ft =>
                     match ft.(ft_arity) with
                     | Ar_Definite =>
                         let es' := new_implicits tu.(abi) pa sz al ++ es in
                         if bool_decide (length ft.(ft_params) = length es') &&
                            forallb (param_ok_c tu) ft.(ft_params)
                         then
                           Atau (Fargs evaluation_order.nd tu ρ
                                   (map (fun '(t, e) => CIarg t e) (combine ft.(ft_params) es')) nil
                                   (CallGFin VCo nfty (_global new_fn.1) (Tptr Tvoid) ft.(ft_params)),
                                 KFnew tu ρ aty oinit :: K)
                         else Agap
                     | Ar_Variadic => Agap
                     end
                 | None => Agap
                 end
             | _ , _ , _ , _ => Agap
             end)
      end.

    (** The number of bytes between the start of the storage of an array
        that a new-expression creates and the array ([expr.new]/16): the
        C++ implementation keeps the number of elements there. [expr.new]
        does not give this number. The machine uses the number of the
        Itanium C++ ABI (2.7, "Array Construction and Destruction APIs"):
        none if the elements are trivially destructible, else the size of
        <<size_t>> or the alignment [al] of the elements, if larger. The
        logic permits each number ([wp_operand_array_new]).
        TODO: the Itanium ABI also uses the bytes for a class with a
        deallocation function for arrays that has a size parameter. The machine
        stops at a delete-expression for such an array, and at the
        new-expression if the AST tells the deallocation function. *)
    Definition array_overhead (tu : translation_unit) (ety : type) (al : N) : N :=
      if is_trivially_destructible tu ety then 0%N
      else N.max (default 0%N (size_of σ (abi.size_t_type tu.(abi)))) al.

    (** The object pointer of an array [ov] bytes after the storage
        pointer [ps], and the inverse. *)
    Definition array_at (ov : N) (ps : ptr) : ptr :=
      if bool_decide (ov = 0%N) then ps else ps ,, o_sub σ Tuchar (Z.of_N ov).
    Definition array_storage (ov : N) (p : ptr) : ptr :=
      if bool_decide (ov = 0%N) then p else p ,, o_sub σ Tuchar (- Z.of_N ov).

    (** The deletion of the object [q] of type [t] ([wp_delete_obj]), with
        the result [r]. The deallocation function is that of the class [t]
        ([delete_operator.delete_for]). [q] must be the object that a
        new-expression created with this type ([Fdelete]). Then the
        destruction of the object ([Ffree], as for a local object), then the
        call of the deallocation function ([Fdealloc]). A destroying operator
        delete destroys the object itself ([expr.delete]); for such a
        function, [q] can also be a base class subobject ([ENbase]). *)
    Definition delete_cfg (tu : translation_unit) (global : bool) (fn : obj_name) (t : type)
        (q : ptr) (r : res) (K : list frame) : cfg :=
      match delete_operator.delete_for (genv_tu σ) global fn t , size_of σ t with
      | Some op , Some sz =>
          match op.2.(delete_operator.destroying) with
          | None => (Fdelete op t t sz 0 q r, K)
          | Some _ =>
              (* The destruction in the function is for a mutable object
                 ([class.dtor]/5), but the machine permits a write too early:
                 before the destructor starts. *)
              let f := Fdealloc op t sz q r in
              match decompose_type t with
              | (cv, Tnamed cls) =>
                  if q_const cv
                  then (Fend_new ENbase t q (Fconst (cQp.const 1) (cQp.mut 1) q (Tnamed cls)),
                        KFthen f :: K)
                  else (Fend_new ENbase t q f, K)
              | _ => (Fend_new ENbase t q f, K)
              end
          end
      | _ , _ => (Fgap, K)
      end.

    (** A delete-expression for a null pointer of type [Tptr t]: it is
        unspecified if it calls the deallocation function ([expr.delete]/6).
        Clang does so with <<-Oz>> for one object, but not for a class with a
        virtual destructor or a destroying operator delete. GCC does not.
        The result is the call, where the machine can also do it. *)
    Definition null_dealloc (global : bool) (fn : obj_name) (t : type)
        (r : res) (K : list frame) : option cfg :=
      let tu := genv_tu σ in
      let virt :=
        match drop_qualifiers t with
        | Tnamed cls =>
            match tu.(types) !! cls with
            | Some (Gstruct st) => has_virtual_dtor st
            | Some (Gvstruct vs) => has_virtual_dtor vs.(vs_struct)
            | _ => false
            end
        | _ => false
        end in
      if virt then None else
      match delete_operator.delete_for tu global fn t , size_of σ t with
      | Some op , Some sz =>
          match op.2.(delete_operator.destroying) , tu.(symbols) !! op.1 with
          | None , Some (Ofunction _) => Some (Fdealloc op t sz nullptr r, K)
          | _ , _ => None
          end
      | _ , _ => None
      end.

    (** [delete_cfg] for the array of [n] elements of type [ety] at [p]. The
        elements are destroyed, the last one first. The machine does not
        model a deallocation function with a size parameter if the storage
        has no bytes before the array: see [array_overhead]. *)
    Definition delete_arr_cfg (tu : translation_unit) (global : bool) (fn : obj_name)
        (ety : type) (n : N) (p : ptr) (r : res) (K : list frame) : cfg :=
      match delete_operator.delete_for (genv_tu σ) global fn (Tincomplete_array ety) ,
            size_of σ (Tarray ety n) , align_of (σ:=σ) ety with
      | Some op , Some sz , Some al =>
          let ov := array_overhead tu ety al in
          if (if op.2.(delete_operator.destroying) is Some _ then true else false) ||
             (op.2.(delete_operator.size_arg) && bool_decide (ov = 0%N))
          then (Fgap, K)
          else
            (Fdelete op (Tarray ety n) ety (ov + sz) ov p r, K)
      | _ , _ , _ => (Fgap, K)
      end.

    (** The paths from the class [cls] to its base class [target], without
        [cls]. [None]: a class with virtual bases, or a class without a
        definition, which the machine does not search, or more than [fuel]
        levels of bases. *)
    Fixpoint base_paths (fuel : nat) (cls target : globname) : option (list (list globname)) :=
      if bool_decide (cls = target) then Some [nil] else
      match fuel with
      | O => None
      | S fuel =>
          match (genv_tu σ).(types) !! cls with
          | Some (Gstruct st) =>
              foldr (fun b acc =>
                ps ← acc;
                qs ← base_paths fuel b.1 target;
                Some ((cons b.1 <$> qs) ++ ps)) (Some nil) st.(s_bases)
          | Some (Gunion _) => Some nil
          | _ => None
          end
      end.

    (** The call of a deallocation function ([Fdealloc]) with the pointer,
        then the arguments that [op] tells: <<std::destroying_delete_t>>, the
        size, the alignment. The code of a function of the C++ runtime is a
        builtin function ([mem_code]). The parameter of a destroying operator
        delete that the class inherits is a pointer to the base class.
        The machine misses three kinds of undefined behavior: an alignment
        that is not that of the allocation; storage from another family of
        allocation functions, or a wrong size, for a deallocation function
        that the program replaces; a wrong size if the program replaces the
        allocation function ([new.delete.single], [new.delete.array]). *)
    Definition plan_dealloc (op : obj_name * delete_operator.t) (ty : type)
        (sz : N) (p : ptr) (r : res) (K : list frame) : action :=
      let tu := genv_tu σ in
      let d := op.2 in
      let obj t := Eaddrof (Eopaque_ref 0 (Tref t)) in
      let first :=
        match d.(delete_operator.destroying) with
        | None => Some [Ecast (Cbitcast (Tptr Tvoid)) (obj Tuchar)]
        | Some c =>
            match drop_qualifiers ty with
            | Tnamed cls =>
                match base_paths 64 cls c with
                | Some [nil] => Some [obj (Tnamed c); Einitlist nil None Tdestroying_delete_t]
                | Some [path] =>
                    Some [Ecast (Cderived2base (Tnamed <$> removelast path) (Tptr (Tnamed c)))
                            (obj (Tnamed cls));
                          Einitlist nil None Tdestroying_delete_t]
                | _ => None
                end
            | _ => None
            end
        end in
      match tu.(symbols) !! op.1 , align_of (σ:=σ) ty , first with
      | Some (Ofunction f) , Some al , Some first =>
          let args := first ++
            (if d.(delete_operator.size_arg)
             then [Eint (Z.of_N sz) (abi.size_t_type tu.(abi))] else nil) ++
            (if d.(delete_operator.align_arg)
             then [Ecast (Cintegral Talign_val_t)
                     (Eint (Z.of_N al) (abi.size_t_type tu.(abi)))] else nil) in
          Atau (Fdiscard tu (Rbind (localname.opaque 0) p (Remp None None Tvoid))
                  (Ecall (Ecast Cfun2ptr (Eglobal op.1 (type_of_value (Ofunction f)))) args),
                KFdealloc tu r :: K)
      | _ , _ , _ => Agap
      end.

    (** A new-expression for an array of [cnt] elements of type [aty]
        ([wp_operand_array_new]), after the bound: the arguments and the
        call of the allocation function, as for one object ([plan_new]).
        The size argument is the size of the array and of the bytes of
        [array_overhead]. If this size is not a value of <<size_t>>, the
        new-expression throws an exception ([expr.new]/8), which the
        machine does not model. An allocation function that does not
        allocate (a placement form of the C++ library) gets the size of the
        array. *)
    Definition plan_new_arr (tu : translation_unit) (ρ : region) (new_fn : name * type)
        (es : list Expr) (alloc pa : bool) (aty : type) (cnt : N) (oinit : option Expr)
        (free : FreeTemps.t) (K : list frame) : action :=
      let arr := Tarray aty cnt in
      let nfty := normalize_type new_fn.2 in
      match size_of σ arr , align_of (σ:=σ) aty , as_function nfty with
      | Some sz , Some al , Some ft =>
          let ov := if alloc then array_overhead tu aty al else 0%N in
          (* A member function <<operator delete[]>> with a size parameter: see
             [array_overhead]. *)
          let sized := match K with
                       | KFnew_guard _ (Some c) _ _ :: _ =>
                           c.(new_cleanup.pass_size) &&
                           (if c.(new_cleanup.fn).1 is Nscoped _ _ then true else false)
                       | _ => false
                       end in
          if alloc && sized && bool_decide (ov = 0%N) then Agap else
          let es' := new_implicits tu.(abi) pa (ov + sz) al ++ es in
          if bool_decide (2 ^ (8 * default 8 (size_of σ (abi.size_t_type tu.(abi)))) <= ov + sz)%N
          then Agap else
          match ft.(ft_arity) with
          | Ar_Definite =>
              if bool_decide (length ft.(ft_params) = length es') &&
                 forallb (param_ok_c tu) ft.(ft_params)
              then
                Atau (Fargs evaluation_order.nd tu ρ
                        (map (fun '(t, e) => CIarg t e) (combine ft.(ft_params) es')) nil
                        (CallGFin VCo nfty (_global new_fn.1) (Tptr Tvoid) ft.(ft_params)),
                      KFnew_arr tu ρ arr ov alloc oinit free :: K)
              else Agap
          | Ar_Variadic => Agap
          end
      | _ , _ , _ => Agap
      end.

    Definition plan_operand (tu : translation_unit) (ρ : region) (e : Expr)
        (K : list frame) : action :=
      match e with
      | Eint n ty =>
          Atyped (has_type_prop (Vint n) (drop_qualifiers ty))
            (Fret (Rval (Vint n) 1), K)
      | Echar c ty =>
          Atyped (has_type_prop (Vchar c) (drop_qualifiers ty))
            (Fret (Rval (Vchar c) 1), K)
      | Ebool b => Atau (Fret (Rval (Vbool b) 1), K)
      | Enull => Atau (Fret (Rval (Vptr nullptr) 1), K)
      | Ecast Cl2r e =>
          match glval_cat e with
          | Some vc => Atau (Feval vc tu ρ e, KFl2r (erase_qualifiers (type_of e)) :: K)
          | None => Agap
          end
      | Ecast Cl2r_bitfield e => Atau (Fbf tu ρ e, KFbf_l2r (erase_qualifiers (type_of e)) :: K)
      | Ecast Cint2bool e => Atau (Feval VCo tu ρ e, KFint2bool (type_of e) :: K)
      | Ecast Cptr2bool e => Atau (Feval VCo tu ρ e, KFptr2bool :: K)
      | Ecast (Cintegral t) e => Atau (Feval VCo tu ρ e, KFintegral tu (type_of e) t :: K)
      | Ecast Cfloat2bool e => Atau (Feval VCo tu ρ e, KFfloat tu (type_of e) Tbool :: K)
      | Ecast (Cfloat2int t) e | Ecast (Cint2float t) e =>
          Atau (Feval VCo tu ρ e, KFfloat tu (type_of e) t :: K)
      | Ecast (Cfloat t) e =>
          Atau (Feval VCo tu ρ e, KFfloat tu (type_of e) t :: KFany_nan t :: K)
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
              | None => Agap
              end
          | _ , _ => Agap
          end
      (* The complete machine: the conversion of a pointer to a pointer to
         a virtual base ([wp_operand_cast_derived2vbase]). *)
      | Ecast (Cderived2vbase (Tptr ty)) e =>
          Adiff
            (match drop_qualifiers <$> unptr (type_of e), drop_qualifiers ty with
             | Some (Tnamed derived) , Tnamed vb =>
                 Atau (Feval VCo tu ρ e, KFvbcast derived vb ty true :: K)
             | _ , _ => Agap
             end)
      | Ecast (Cbase2derived path (Tptr ty)) e =>
          match drop_qualifiers <$> unptr (type_of e), drop_qualifiers ty with
          | Some (Tnamed base) , Tnamed derived =>
              match base_to_derived_ty (σ:=σ) derived (path ++ [Tnamed base]) with
              | Some off => Atau (Feval VCo tu ρ e, KFoffset off :: K)
              | None => Agap
              end
          | _ , _ => Agap
          end
      (* This follows [wp_operand_cast_dynamic_ptr] and
         [wp_operand_cast_dynamic_void]: the operand, then [KFdyncast]. *)
      | Ecast (Cdynamic (Tptr ty)) e =>
          match drop_qualifiers <$> unptr (type_of e), drop_qualifiers ty with
          | Some (Tnamed src) , Tnamed target =>
              Atau (Feval VCo tu ρ e, KFdyncast src (Some target) :: K)
          | Some (Tnamed src) , Tvoid => Atau (Feval VCo tu ρ e, KFdyncast src None :: K)
          | _ , _ => Agap
          end
      | Ecast Carray2ptr e =>
          match glval_cat e with
          | Some vc => Atau (Feval vc tu ρ e, KFaddrof :: K)
          | None => Agap
          end
      | Ecast Cuser e | Ecast (Cctor _) e | Eexplicit_cast _ _ e =>
          Atau (Feval VCo tu ρ e, K)
      | Eimplicit_init t =>
          match zero_init_val tu t with
          | Some v => Atau (Fret (Rval v 1), K)
          | None =>
              (* The complete machine: a pointer to member. *)
              Adiff
                (match mptr_null t with
                 | Some v => Atau (Fret (Rval v 1), K)
                 | None => Agap
                 end)
          end
      | Eunop o e ty =>
          Atau (Feval VCo tu ρ e,
                KFunop tu o (drop_qualifiers (type_of e)) (drop_qualifiers ty) :: K)
      | Ebinop o e1 e2 ty =>
          match to_operator o with
          | Some oo =>
              plan2 (evaluation_order.order_of (language_version tu) oo)
                (Feval VCo tu ρ e1) (Feval VCo tu ρ e2)
                (binop_op2 tu o (drop_qualifiers (type_of e1)) (drop_qualifiers (type_of e2))
                   (drop_qualifiers ty)) K
          | None => Agap
          end
      | Eaddrof e => Atau (Feval VCl tu ρ e, KFaddrof :: K)
      | Eseqand e1 e2 =>
          Atau (Feval VCo tu ρ e1, KFseqand (type_of e1) (type_of e2) tu ρ e2 :: K)
      | Eseqor e1 e2 =>
          Atau (Feval VCo tu ρ e1, KFseqor (type_of e1) (type_of e2) tu ρ e2 :: K)
      | Ecomma e1 e2 => Atau (Fdiscard tu ρ e1, KFcomma VCo tu ρ e2 :: K)
      | Eif tst th el _ =>
          Atau (Feval VCo tu ρ tst, KFcond VCo (type_of tst) tu ρ th el :: K)
      | Eif2 n common tst th el _ =>
          plan_cond2_common tu ρ common (KFcond2 VCo tu ρ n tst th el) K
      (* This follows [wp_operand_opaque_ref]. *)
      | Eopaque_ref n t =>
          if is_value_type t
          then Atau (Feval VCo tu ρ (Ecast Cl2r (Evar (localname.opaque n) t)), K)
          else Agap
      | Eimplicit e => Atau (Feval VCo tu ρ e, K)
      (* [wp_operand_choice] *)
      | Echoice nil => Agap
      | Echoice (e :: nil) => Atau (Feval VCo tu ρ e, K)
      | Echoice (e :: es) => Achoice (Feval VCo tu ρ e, K) (Feval VCo tu ρ (Echoice es), K)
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
              else Agap
          | _ => Agap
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
            | None => Agap
            end
          else Agap
      | Ealignof ety _ =>
          if ty_eq (type_of e) (abi.size_t_type (genv_abi σ)) then
            match align_of (σ:=σ) (drop_reference (match ety with inl t => t | inr e => type_of e end)) with
            | Some n =>
                Apure (fun c' => has_type_prop (Vn n) (abi.size_t_type (genv_abi σ)) /\
                                 c' = (Fret (Rval (Vn n) 1), K))
            | None => Agap
            end
          else Agap
      | Ecall f es => plan_ecall VCo tu ρ f es (type_of (Ecall f es)) K
      (* The complete machine: <<va_arg>>. *)
      | Eva_arg e ty =>
          (* A variable of pointer type, not a reference: a parameter that the
             function declares with the type <<va_list>>. *)
          let param := match e with
                       | Ecast Cl2r (Evar _ t) => if drop_qualifiers t is Tptr _ then true else false
                       | _ => false
                       end in
          Adiff (Atau (Feval VCo tu ρ e, KFva_arg param ty :: K))
      | Epostinc e ty => plan_incdec tu ρ Badd e false K
      | Epostdec e ty => plan_incdec tu ρ Bsub e false K
      | Emember_ignore arrow obj e => plan_ignore VCo tu ρ arrow obj e K
      | Emember_call arrow (inl (fn, Direct, fty)) obj es =>
          plan_emcall VCo tu ρ arrow fn fty obj es (type_of e) K
      | Emember_call arrow (inl (fn, ct, fty)) obj es =>
          plan_emcall_vs VCo tu ρ arrow ct fn fty obj es (type_of e) K
      (* The complete machine: pointers to members ([Vmember_ptr]). The value
         has no template arguments, thus the machine does not model the
         address of a specialization of a member function template ([Ninst]). *)
      | Emember_call arrow (inr pf) obj es =>
          Adiff (plan_mptr_call tu ρ arrow obj pf es
                   (fun fty => CallPFin VCo fty (type_of e)) K)
      | Eglobal_member nm _ =>
          Adiff
            (match nm with
             | Nscoped cls m =>
                 (* The class must have the data member. *)
                 if has_unsupportedN nm ||
                    (bool_decide (fn_quals m = None) && bool_decide (offset_of σ cls m = None))
                 then Agap
                 else Atau (Fret (Rval (Vmember_ptr cls (Some m)) 1), K)
             | _ => Agap
             end)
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
              else Agap
          | None => Agap
          end
      (* This follows [wp_operand_initlist_default]. The incomplete machine
         loops at the pointer types: BRiCk does not give [has_type] for the
         null pointer at each pointer type. The complete machine gives the
         null pointer (<https://eel.is/c++draft/dcl.init.general#6.3>). *)
      | Einitlist nil None t =>
          match get_default t with
          | Some v =>
              if nonptr_prim_type t then
                Atyped (has_type_prop v (drop_qualifiers t)) (Fret (Rval v 1), K)
              else
                Adiff
                  (Atyped (has_type_prop v (drop_qualifiers t)) (Fret (Rval v 1), K))
          | None =>
              (* The complete machine: [get_default] has no value for the
                 enumeration types; [zero_init_val] has. *)
              Adiff
                (match zero_init_val tu t with
                 | Some v => Atyped (has_type_prop v (drop_qualifiers t)) (Fret (Rval v 1), K)
                 | None =>
                     match mptr_null t with
                     | Some v => Atau (Fret (Rval v 1), K)
                     | None => Agap
                     end
                 end)
          end
      (* This follows [wp_operand_initlist_prim]. The rule is [False] at the
         scalar types outside [prim_initializable] (the floating-point types
         and the types of pointers to members): the incomplete machine loops.
         The complete machine has the same step at each type: the value of
         [T{e}] is the value of [e]
         (<https://eel.is/c++draft/dcl.init.list#3.9>). *)
      | Einitlist (e :: nil) None t =>
          if prim_initializable t && ty_eq (type_of e) t then Atau (Feval VCo tu ρ e, K)
          else
            Adiff
              (if ty_eq (type_of e) t then Atau (Feval VCo tu ρ e, K)
               else Agap)
      (* This follows [wp_operand_pseudo_destructor] and
         [wp_operand_pseudo_destructor_arrow]: the evaluation of the object,
         then the result [Vvoid]. *)
      (* The complete machine: the index of [Earrayloop_init]
         ([wp_operand_arrayloop_index]). *)
      | Earrayloop_index level ty =>
          Adiff
            (match get_location ρ (localname.arrayloop_index level) with
             | Some p => Aload (erase_qualifiers ty) p (fun v => (Fret (Rval v 1), K))
             | None => Agap
             end)
      (* The complete machine: the conversion of a pointer to an integer
         type ([wp_operand_ptr2int]). *)
      | Ecast (Cptr2int ty) e =>
          Adiff
            (match drop_qualifiers (type_of e) , ty with
             | Tptr _ , Tnum sz sgn => Atau (Feval VCo tu ρ e, KFptr2int sz sgn :: K)
             | _ , _ => Agap
             end)
      (* The complete machine: exceptions. *)
      | Ethrow ty _ init => Adiff (plan_throw tu ρ ty init K)
      | Erethrow => Adiff (plan_rethrow K)
      | Enew new_fn es (new_form.Allocating pa) aty None oinit cl =>
          plan_new tu ρ new_fn es pa aty oinit (new_frames tu cl (length es) K)
      | Enew new_fn es new_form.NonAllocating aty None oinit _ =>
          plan_new tu ρ new_fn es false aty oinit K
      (* The complete machine: a new-expression for an array
         ([wp_operand_array_new]): the bound first, then [KFnew_bound]. *)
      | Enew new_fn es form aty (Some bound) oinit cl =>
          Adiff
            (Atau (Feval VCo tu ρ bound,
                   KFnew_bound tu ρ new_fn es
                     (if form is new_form.Allocating _ then true else false)
                     (if form is new_form.Allocating pa then pa else false)
                     aty oinit ::
                   match form with
                   | new_form.Allocating _ => new_frames tu cl (length es) K
                   | new_form.NonAllocating => K
                   end))
      (* The complete machine: a statement expression (a GNU extension). The
         body runs as the body of a function whose result is the value of
         its last statement, with the local variables of the enclosing
         function ([region_ret]). The machine does not support a body
         with a statement that can leave it ([stmt_stays]): such a statement
         ends the enclosing statement or function, not the body only. *)
      | Estmt s ty =>
          Adiff
            (if negb (stmt_stays false false s) then Agap else
             let run (body : Stmt) :=
               Atau (Fexec tu (region_ret ty ρ) body,
                     KFcall ty nil :: KFcall_ret tu VCo ty 1 1 :: KFstmt_expr :: K) in
             if bool_decide (drop_qualifiers ty = Tvoid) then run s else
             match s with
             | Sseq ss =>
                 match rev ss with
                 | last :: rest =>
                     match stmt_value last with
                     | Some r => run (Sseq (rev rest ++ [r]))
                     | None => Agap
                     end
                 | nil => Agap
                 end
             | _ => Agap
             end)
      | Eoffsetof gn f rty =>
          match drop_qualifiers gn with
          | Tnamed cls =>
              match offset_of σ cls (Nid f) with
              | Some z =>
                  Atyped (has_type_prop (Vint z) (drop_qualifiers rty)) (Fret (Rval (Vint z) 1), K)
              | None => Agap
              end
          | _ => Agap
          end
      (* The complete machine: a delete-expression for one object
         ([wp_operand_delete]) or for an array ([wp_operand_array_delete];
         [ty] is the type of the elements). *)
      | Edelete is_arr global del_fn e ty =>
          Adiff
            (Atau (Feval VCo tu ρ e,
                   (if is_arr then KFdelete_arr tu global del_fn ty
                    else KFdelete tu global del_fn ty) :: K))
      | Epseudo_destructor arrow t e =>
          if pseudo_dtor_type t then
            match (if arrow then (Ederef e <$> unptr (type_of e)) else Some e) with
            | Some e' =>
                match glval_cat e' with
                | Some vc => Atau (Feval vc tu ρ e', KFdiscard :: KFconst Vvoid :: K)
                | None => Agap
                end
            | None => Agap
            end
          else Agap
      | _ => Agap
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
      | _ , _ => Agap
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
      | _ , _ , _ => Agap
      end.

    Definition plan_derived2base (tu : translation_unit) (ρ : region) (path : list type)
        (ty : type) (e : Expr) (K : list frame) : action :=
      match drop_qualifiers (type_of e), drop_qualifiers ty with
      | Tnamed derived , Tnamed base =>
          plan_glcast tu ρ ty (derived_to_base_ty (σ:=σ) derived (path ++ [Tnamed base])) e K
      | _ , _ => Agap
      end.

    (** The conversion of a glvalue to a glvalue of a virtual base
        ([wp_lval_cast_derived2vbase]): the memory gives the location
        ([KFvbcast]). *)
    Definition plan_d2vbase (tu : translation_unit) (ρ : region) (ty : type) (e : Expr)
        (K : list frame) : action :=
      match drop_qualifiers (type_of e), drop_qualifiers ty , glval_cat e with
      | Tnamed derived , Tnamed vb , Some vc =>
          Atau (Feval vc tu ρ e, KFvbcast derived vb ty false :: K)
      | _ , _ , _ => Agap
      end.

    Definition plan_base2derived (tu : translation_unit) (ρ : region) (path : list type)
        (ty : type) (e : Expr) (K : list frame) : action :=
      match drop_qualifiers (type_of e), drop_qualifiers ty with
      | Tnamed base , Tnamed derived =>
          plan_glcast tu ρ ty (base_to_derived_ty (σ:=σ) derived (path ++ [Tnamed base])) e K
      | _ , _ => Agap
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
                    | _ => (Fgap, K)
                    end)
              | _ => Atau (Fret (Rloc p 1), K)
              end
          | None => Agap
          end
      | Ederef e ty => Atau (Feval VCo tu ρ e, KFderef (erase_qualifiers ty) :: K)
      | Eassign l r ty =>
          (* A well-typed assignment stores a value of the type of the object. *)
          if bool_decide (erase_qualifiers (type_of r) = erase_qualifiers ty) then
            plan2 (evaluation_order.order_of (language_version tu) OOEqual)
              (Feval VCl tu ρ l) (Feval VCo tu ρ r) (Oassign (erase_qualifiers ty)) K
          else Agap
      | Eassign_op o l r ty => plan_assign_op tu ρ o l r ty K
      | Epreinc e ty => plan_incdec tu ρ Badd e true K
      | Epredec e ty => plan_incdec tu ρ Bsub e true K
      | Ecomma e1 e2 => Atau (Fdiscard tu ρ e1, KFcomma VCl tu ρ e2 :: K)
      | Eif tst th el _ =>
          Atau (Feval VCo tu ρ tst, KFcond VCl (type_of tst) tu ρ th el :: K)
      | Eif2 n common tst th el _ =>
          plan_cond2_common tu ρ common (KFcond2 VCl tu ρ n tst th el) K
      | Eimplicit e => Atau (Feval VCl tu ρ e, K)
      (* [wp_lval_choice] *)
      | Echoice nil => Agap
      | Echoice (e :: nil) => Atau (Feval VCl tu ρ e, K)
      | Echoice (e :: es) => Achoice (Feval VCl tu ρ e, K) (Feval VCl tu ρ (Echoice es), K)
      | Eandclean e => Atau (Feval VCl tu ρ e, KFclean tu :: K)
      | Eglobal x ty =>
          let p := _global (resolve:=σ) x in
          match drop_qualifiers ty with
          | Tref rty | Trv_ref rty =>
              Aload (Tref (erase_qualifiers rty)) p (fun w =>
                match w with
                | Vptr r => (Fret (Rloc r 1), K)
                | _ => (Fgap, K)
                end)
          | _ => Atau (Fret (Rloc p 1), K)
          end
      | Ecast (Cnoop (Tref _)) e =>
          match glval_cat e with
          | Some vc => Atau (Feval vc tu ρ e, K)
          | None => Agap
          end
      (* The complete machine: the other glvalue casts without an effect. *)
      | Ecast (Cnoop _) e =>
          Adiff (match glval_cat e with
                 | Some vc => Atau (Feval vc tu ρ e, K)
                 | None => Agap
                 end)
      | Ecast Cuser e => Adiff (Atau (Feval VCl tu ρ e, K))
      (* The complete machine: a string literal is an array of <<const>>
         characters with a zero at the end ([wp_lval_string]). The machine
         makes a new object at each evaluation and never destroys it. Thus
         two evaluations of one literal give different objects; C++ gives
         one object for one evaluation site
         (<https://eel.is/c++draft/lex.string#9>). brick-lean has the same
         limit. *)
      | Estring chars (Tchar_ ct) =>
          Adiff
            (let vs := (Vchar <$> literal_string.to_list_N chars) ++ [Vchar 0%N] in
             Aalloc_array (Tchar_ ct) (lengthN vs) (fun p =>
               (Fclaim (Tchar_ ct) (lengthN vs) p
                  (Fstores (Tchar_ ct) true p (combine (seqN 0 (lengthN vs)) vs)),
                KFthen_ret (Rloc p 1) :: K)))
      | Ecast (Cderived2base path (Tref ty)) e => plan_derived2base tu ρ path ty e K
      | Ecast (Cderived2vbase (Tref ty)) e => Adiff (plan_d2vbase tu ρ ty e K)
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
      (* The complete machine: pointers to members. *)
      | Emember_call arrow (inr pf) obj es =>
          Adiff (plan_mptr_call tu ρ arrow obj pf es
                   (fun fty => CallPFin VCl fty (type_of e)) K)
      | Ebinop o e1 e2 ty => Adiff (plan_mptr_field tu ρ o e1 e2 ty K)
      | Eoperator_call oo oi es => plan_opcall VCl tu ρ oo oi es (type_of e) K
      | Ematerialize_temp e Lvalue => plan_temp tu ρ e K
      (* The complete machine: exceptions. *)
      | Ethrow ty _ init => Adiff (plan_throw tu ρ ty init K)
      | Erethrow => Adiff (plan_rethrow K)
      (* The complete machine: a lifetime-extended temporary. *)
      | Eextended_temp e Lvalue owner => Adiff (plan_ext_temp tu ρ e owner K)
      (* This follows [wp_lval_explicit_cast]. *)
      | Eexplicit_cast _ _ e => Atau (Feval VCl tu ρ e, align_frames e K)
      (* This follows [wp_lval_opaque_ref]. *)
      | Eopaque_ref n (Tref t) => Atau (Feval VCl tu ρ (Evar (localname.opaque n) t), K)
      (* This follows [wp_lval_typeid_type] and [wp_lval_typeid_expr]. *)
      | Etypeid (inl ty) t =>
          if typeid_ok ty then Atau (Ftypeinfo ty t 1, K)
          else
            (* The complete machine: a pointer to data member. *)
            Adiff (if mptr_typeid_ok ty then Atau (Ftypeinfo ty t 1, K) else Agap)
      | Etypeid (inr e) t =>
          match drop_qualifiers (type_of e) , glval_cat e with
          | Tnamed cls , Some vc => Atau (Feval vc tu ρ e, KFtypeid cls t :: K)
          | _ , _ => Agap
          end
      | _ => Agap
      end.

    Definition plan_xval (tu : translation_unit) (ρ : region) (e : Expr)
        (K : list frame) : action :=
      match e with
      | Ecomma e1 e2 => Atau (Fdiscard tu ρ e1, KFcomma VCx tu ρ e2 :: K)
      | Eif tst th el _ =>
          Atau (Feval VCo tu ρ tst, KFcond VCx (type_of tst) tu ρ th el :: K)
      | Eif2 n common tst th el _ =>
          plan_cond2_common tu ρ common (KFcond2 VCx tu ρ n tst th el) K
      | Eimplicit e => Atau (Feval VCx tu ρ e, K)
      (* [wp_xval_choice] *)
      | Echoice nil => Agap
      | Echoice (e :: nil) => Atau (Feval VCx tu ρ e, K)
      | Echoice (e :: es) => Achoice (Feval VCx tu ρ e, K) (Feval VCx tu ρ (Echoice es), K)
      | Eandclean e => Atau (Feval VCx tu ρ e, KFclean tu :: K)
      | Ecast (Cnoop (Trv_ref _)) e =>
          match glval_cat e with
          | Some vc => Atau (Feval vc tu ρ e, K)
          | None => Agap
          end
      (* The complete machine: the other glvalue casts without an effect. *)
      | Ecast (Cnoop _) e =>
          Adiff (match glval_cat e with
                 | Some vc => Atau (Feval vc tu ρ e, K)
                 | None => Agap
                 end)
      | Ecast Cuser e => Adiff (Atau (Feval VCx tu ρ e, K))
      | Ecast (Cderived2base path (Trv_ref ty)) e => plan_derived2base tu ρ path ty e K
      | Ecast (Cderived2vbase (Trv_ref ty)) e => Adiff (plan_d2vbase tu ρ ty e K)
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
      (* The complete machine: pointers to members. *)
      | Emember_call arrow (inr pf) obj es =>
          Adiff (plan_mptr_call tu ρ arrow obj pf es
                   (fun fty => CallPFin VCx fty (type_of e)) K)
      | Ebinop o e1 e2 ty => Adiff (plan_mptr_field tu ρ o e1 e2 ty K)
      | Eoperator_call oo oi es => plan_opcall VCx tu ρ oo oi es (type_of e) K
      | Ematerialize_temp e Xvalue => plan_temp tu ρ e K
      (* The complete machine: exceptions. *)
      | Ethrow ty _ init => Adiff (plan_throw tu ρ ty init K)
      | Erethrow => Adiff (plan_rethrow K)
      (* The complete machine: a lifetime-extended temporary. *)
      | Eextended_temp e Xvalue owner => Adiff (plan_ext_temp tu ρ e owner K)
      (* This follows [wp_xval_explicit_cast]. *)
      | Eexplicit_cast _ _ e => Atau (Feval VCx tu ρ e, align_frames e K)
      (* This follows [wp_xval_opaque_ref]. *)
      | Eopaque_ref n (Trv_ref t) => Atau (Feval VCl tu ρ (Evar (localname.opaque n) t), K)
      | _ => Agap
      end.

    (** This follows [wp_discard]. The complete machine also has the two
        cases that the incomplete machine loops on
        (<https://eel.is/c++draft/expr.context#2>):
        - a bit-field glvalue: the evaluation of the glvalue ([Fbf]), without
          a read of the bit-field;
        - a prvalue that is not a value (a class object, [f();]): the
          machine makes the temporary object ([plan_temp],
          <https://eel.is/c++draft/class.temporary#2.6>), and the end of the
          full expression destroys it. [wp_discard] initializes an object at
          a location for which it gives no storage. *)
    Definition plan_discard (tu : translation_unit) (ρ : region) (e : Expr)
        (K : list frame) : action :=
      match valcat_of e with
      | Lvalue =>
          if is_bf_glvalue e then Adiff (Atau (Fbf tu ρ e, KFbf_discard :: K))
          else Atau (Feval VCl tu ρ e, KFdiscard :: K)
      | Prvalue =>
          if is_value_type (type_of e) then Atau (Feval VCo tu ρ e, KFdiscard :: K)
          else Adiff (plan_temp tu ρ e (KFdiscard :: K))
      | Xvalue =>
          if is_bf_glvalue e then Adiff (Atau (Fbf tu ρ e, KFbf_discard :: K))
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
          else Agap
      | None =>
          match array_scalar qty with
          | Some _ => Atau (Finit tu ρ qty p e, K)
          | None =>
              (* A class type: [wp_init]. *)
              match decompose_type qty with
              | (cv, Tnamed _) => if q_volatile cv then Agap else Atau (Finit tu ρ qty p e, K)
              | _ =>
                  (* The complete machine: an array whose elements are not
                     scalar objects, and a member of reference type
                     ([ref_type]). *)
                  Adiff
                    (match decompose_type qty with
                     | (cv, Tarray _ _) =>
                         if q_volatile cv then Agap else Atau (Finit tu ρ qty p e, K)
                     | (_, Tref t) => plan_initref tu ρ t false p e K
                     | (_, Trv_ref t) => plan_initref tu ρ t true p e K
                     | _ => Agap
                     end)
              end
          end
      end.

    (** This follows [wp_init_initlist_array] and
        [wp_init_implicit_init_array], for arrays of scalars. The dynamic type
        [ty] gives the size ([erase_qualifiers] respects [≡]). The type of
        the initializer gives the element type ([is_array_of]). The machine
        first takes the elements from the arrays that it keeps
        ([Aclaim_array]). *)
    (** The items of the destructor of a class with virtual bases, after
        its body ([wp_dtor]): the fields, the identity, then the
        non-virtual bases, the last one first. *)
    Definition vdtor_items (cls : globname) (st : Struct) : list dtor_item :=
      flat_map (fun m => dtor_subs σ (o_field σ (Field cls m.(mem_name))) m.(mem_type))
        (rev st.(s_fields)) ++
      DIrevert ::
      mjoin ((fun b => [DIsettle b.1;
                        if is_vstruct σ b.1 then DIvsub (o_base σ cls b.1) b.1
                        else DIsub (o_base σ cls b.1) (FKclass b.1)]) <$> rev st.(s_bases)).

    (** The construction of a complete object of the class [cls] with
        virtual bases at [p] by the constructor [cnd]
        ([wp_init_complete_vstruct]): the storage, then the arguments, then
        [Fvctor] ([CallVbFin]). The constructor needs a body in the running
        unit, without delegation. *)
    Definition plan_vctor (tu : translation_unit) (ρ : region) (cls : globname) (p : ptr)
        (cnd : obj_name) (es : list Expr) (K : list frame) : action :=
      match tu.(symbols) !! cnd with
      | Some (Oconstructor c) =>
          let fty := type_of_value (Oconstructor c) in
          match marg_types fty , c.(c_body) with
          | Some (ts, Ar_Definite) , Some (UserDefined ib | CompilerProvided ib) =>
              if bool_decide (length ts = length es) && forallb (param_ok_c tu) ts &&
                 negb (existsb (fun i => bool_decide (i.(init_path) = InitThis)) ib.1)
              then
                Aclaim_obj (Tnamed cls) p
                  (Fargs evaluation_order.nd tu ρ
                     (map (fun '(t, e) => CIarg t e) (combine ts es)) nil
                     (CallVbFin fty cnd p ts cls), K)
              else Agap
          | _ , _ => Agap
          end
      | _ => Agap
      end.

    (** The constructor call [e] on the non-virtual part of the object of
        the class [b] with virtual bases at [pb] ([wp_base_ctor_call]): the
        storage of this part, the own identity of the virtual bases
        ([wp_resettle_vbases]), the arguments, then the call. *)
    Definition plan_base_ctor (tu : translation_unit) (ρ : region) (b : globname) (pb : ptr)
        (e : Expr) (K : list frame) : action :=
      match e with
      | Econstructor cnd es _ =>
          match tu.(symbols) !! cnd with
          | Some (Oconstructor c) =>
              let fty := type_of_value (Oconstructor c) in
              match marg_types fty with
              | Some (ts, Ar_Definite) =>
                  if bool_decide (c.(c_class) = b) && bool_decide (length ts = length es) &&
                     forallb (param_ok_c tu) ts
                  then
                    Aclaim_obj (Tnamed b) pb
                      (Fvb_ident false b pb
                         (Fargs evaluation_order.nd tu ρ
                            (map (fun '(t, e) => CIarg t e) (combine ts es)) nil
                            (CallCFin fty (_global cnd) pb ts)), K)
                  else Agap
              | _ => Agap
              end
          | _ => Agap
          end
      | Eandclean e' => Atau (Fbase_ctor tu ρ b pb e', KFinit_clean tu :: K)
      | _ => Agap
      end.

    (** The initializers of the virtual bases [vps] in [inits]
        ([wpi_vbases]): exactly one for each virtual base, without its
        [Eandclean]. *)
    Definition vb_items (inits : list Initializer) (vps : list (globname * ptr))
        : option (list (globname * ptr * Expr)) :=
      mapM (fun vp => pair vp <$> base_init inits vp.1) vps.

    (** [Fvctor]: the locations of the virtual bases, then the parameters
        and the initializers of the virtual bases. *)
    Definition plan_vctor_start (tu : translation_unit) (cls : globname) (cnd : obj_name)
        (this : ptr) (ps : list ptr) (K : list frame) : action :=
      match tu.(symbols) !! cnd with
      | Some (Oconstructor c) =>
          match c.(c_body) with
          | Some (UserDefined ib | CompilerProvided ib) =>
              Avbases cls this (fun vps =>
                match vb_items ib.1 vps with
                | Some items =>
                    (Fvbind c.(c_params) ps (Remp (Some this) None Tvoid) nil tu items, K)
                | None => (Fgap, K)
                end)
          | _ => Agap
          end
      | _ => Agap
      end.

    (** [plan_bind] for the initializers of the virtual bases. *)
    Definition plan_vbind (ts : list (ident * decltype)) (args : list ptr) (ρ : region)
        (consts : list (ptr * decltype)) (tu : translation_unit)
        (items : list (globname * ptr * Expr)) (K : list frame) : action :=
      match ts , args with
      | nil , nil => Atau (Fvb_inits tu ρ items, KFthen (Fmutables consts) :: K)
      | xty :: ts , pa :: args =>
          let qty := decompose_type xty.2 in
          if q_const qty.1 then
            Atau (Fconst (cQp.mut 1) (cQp.const 1) pa qty.2,
                  KFthen (Fvbind ts args (Rbind xty.1 pa ρ) ((pa, qty.2) :: consts) tu items) :: K)
          else Atau (Fvbind ts args (Rbind xty.1 pa ρ) consts tu items, K)
      | _ , _ => Agap
      end.

    (** The initialization of the virtual bases in order ([wpi_vbases]). A
        virtual base that has virtual bases gets the constructor on its
        non-virtual part. *)
    Definition plan_vb_inits (tu : translation_unit) (ρ : region)
        (items : list (globname * ptr * Expr)) (K : list frame) : action :=
      match items with
      | nil => Atau (Fret Rdone, K)
      | (vb, pvb, e) :: items =>
          Atau (if is_vstruct σ vb then Fbase_ctor tu ρ vb pvb e
                else Finitialize tu ρ (Tnamed vb) pvb e,
                KFvb_inits tu ρ items :: K)
      end.

    (** The destructor of the class [cls] for the non-virtual part: of a
        class with virtual bases, or of a class without them. *)
    Definition nv_dtor (tu : translation_unit) (cls : globname) : option obj_name :=
      match tu.(types) !! cls with
      | Some (Gstruct st) => Some st.(s_dtor)
      | Some (Gvstruct vs) => Some vs.(vs_struct).(s_dtor)
      | _ => None
      end.

    (** [Fvdestroy]. A complete object ([wp_destroy_vstruct]): the virtual
        bases get their own identity ([wp_leave_vbases]), the destructor
        runs on the non-virtual part, then the virtual bases are destroyed
        in the reverse order of their initialization. *)
    Definition plan_vdestroy (tu : translation_unit) (cls : globname) (p : ptr) (whole : bool)
        (K : list frame) : action :=
      match tu.(types) !! cls with
      | Some (Gvstruct vs) =>
          let call vbs := (Fcall (dtor_type cls) (_global vs.(vs_struct).(s_dtor)) [p],
                           KFvdtor_ret tu cls p vbs :: K) in
          if whole then
            Avb_ident false cls p (call (rev (fst <$> vs.(vs_vbases))))
          else Atau (call nil)
      | _ => Agap
      end.

    (** [Fvb_dtors] ([wpd_vbases]): the location of the virtual base from
        the memory, its own identity ([wp_settle_identity_all]), then its
        destructor. *)
    Definition plan_vb_dtors (tu : translation_unit) (cls : globname) (p : ptr)
        (vbs : list globname) (K : list frame) : action :=
      match vbs with
      | nil => Atau (Fret Rdone, K)
      | vb :: vbs =>
          match nv_dtor tu vb with
          | Some dn =>
              Amem (fun m c' => exists pvb,
                mem_vbase σ m cls vb p pvb /\
                c' = (Fident IOsettle vb pvb (Fcall (dtor_type vb) (_global dn) [pvb]),
                      KFvdtor_ret tu cls p vbs :: K))
          | None => Agap
          end
      end.

    (** [Fvimpl] ([vimpl_call]). *)
    Definition plan_vimpl (tq : type_qualifiers) (fty : type) (this : ptr) (args : list ptr)
        (r : dispatch.vimpl) (K : list frame) : action :=
      match r with
      | dispatch.VHere c cpath fn =>
          Atau (Fcall (Tmember_func (tqualified tq (Tnamed c)) fty) (_global fn)
                  (this ,, base_to_derived c cpath :: args), K)
      | dispatch.VAbove phase vb rest top tpath c fn =>
          Amem (fun m c' => exists pd,
            mem_vphase σ m phase vb (this ,, base_to_derived vb rest) pd /\
            match top with
            | None =>
                c' = (Fcall (Tmember_func (tqualified tq (Tnamed c)) fty) (_global fn)
                        (pd ,, derived_to_base phase tpath :: args), K)
            | Some mb =>
                exists pm, mem_vbase σ m phase mb pd pm /\
                c' = (Fcall (Tmember_func (tqualified tq (Tnamed c)) fty) (_global fn)
                        (pm ,, derived_to_base mb tpath :: args), K)
            end)
      end.

    Definition plan_init (tu : translation_unit) (ρ : region) (ty : type) (p : ptr)
        (e : Expr) (K : list frame) : action :=
      match e with
      | Einitlist es fill aty =>
          match array_elem (arr_init_type ty aty) with
          | Some ety =>
              match erase_qualifiers ty with
              | Tarray ety0 sz =>
                  match scalar_type ety , initlist_exprs es fill sz with
                  | Some (ety1, _) , Some es' =>
                      if bool_decide (ety1 = ety0) then
                        Aclaim_array ety0 sz p (Finitlist tu ρ ety p es' 0 1, K)
                      else Agap
                  | _ , _ =>
                      (* The complete machine: elements that are not scalar
                         objects (class objects, arrays). The temporaries of
                         the initializer of an element without an expression
                         in the list are destroyed before the next element
                         (<https://eel.is/c++draft/class.temporary#5>). *)
                      Adiff
                        (match scalar_type ety , initlist_exprs es (Eandclean <$> fill) sz with
                         | None , Some es' =>
                             if bool_decide (erase_qualifiers ety = ety0) then
                               Aclaim_array ety0 sz p (Finitlist tu ρ ety p es' 0 1, K)
                             else Agap
                         | _ , _ => Agap
                         end)
                  end
              | _ => Agap
              end
          | None =>
              (* This follows [wp_init_initlist_struct] for a non-<<const>>
                 object of a class of [struct_fields]: the machine gives the
                 storage ([Aclaim_obj]), which becomes the fields
                 ([Aopen_struct]), then initializes the fields in order
                 ([wp_each]). *)
              match fill , decompose_type ty with
              | None , (cv, Tnamed cls) =>
                  (* The complete machine: a <<const>> object is initialized
                     as an object of the class, then it becomes constant
                     ([KFinit_const], <https://eel.is/c++draft/class.ctor#class.ctor.general-5>). *)
                  if q_const cv then Adiff (Atau (Finit tu ρ (Tnamed cls) p e, KFinit_const cls p :: K)) else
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
                          else
                            (* The complete machine: an aggregate with bases
                               ([wp_struct_initlist]): the bases in order,
                               the identity of the object, then the fields.
                               The temporaries stay to the end of the full
                               expression. *)
                            Adiff
                              (if negb (has_vtable st) &&
                                  bool_decide (length es = length st.(s_bases) + length st.(s_fields))
                               then
                                 Aclaim_obj (Tnamed cls) p
                                   (Fopen cls p (Feach tu ρ
                                      ((fun '(b, e) => (p ,, _base cls b.1, Tnamed b.1, e))
                                         <$> combine st.(s_bases) es)
                                      FreeTemps.id),
                                    KFagg_ident tu ρ cls p
                                      ((fun '(m, e) =>
                                          (p ,, _field (Field cls m.(mem_name)), m.(mem_type), e))
                                         <$> combine st.(s_fields) (skipn (length st.(s_bases)) es))
                                    :: K)
                               else Agap)
                      | None =>
                          (* The complete machine: a class of [struct_ok_c]
                             (fields of array type). *)
                          Adiff
                            (if struct_ok_c st && negb (has_vtable st) &&
                                bool_decide (length es = length st.(s_bases) + length st.(s_fields))
                             then
                               Aclaim_obj (Tnamed cls) p
                                 (Fopen cls p (Feach tu ρ
                                    ((fun '(b, e) => (p ,, _base cls b.1, Tnamed b.1, e))
                                       <$> combine st.(s_bases) es)
                                    FreeTemps.id),
                                  KFagg_ident tu ρ cls p
                                    ((fun '(m, e) =>
                                        (p ,, _field (Field cls m.(mem_name)), m.(mem_type), e))
                                       <$> combine st.(s_fields) (skipn (length st.(s_bases)) es))
                                  :: K)
                             else Agap)
                      end
                  | _ => Agap
                  end
              | _ , _ => Agap
              end
          end
      | Eimplicit_init aty =>
          (* The incomplete machine loops at the elements of pointer type:
             BRiCk does not give [has_type] for the null pointer at each
             pointer type. The complete machine has the same steps as for the
             other scalar types. *)
          match array_elem (arr_init_type ty aty) with
          | Some ety =>
              match erase_qualifiers ty with
              | Tarray ety0 sz =>
                  match scalar_type ety , get_default ety with
                  | Some (ety1, c) , Some v =>
                      if bool_decide (ety1 = ety0) && nonptr_prim_type ety1 then
                        Atyped (has_type_prop v ety1)
                          (Fclaim ety0 sz p (Ffill ety0 c p v (seqN 0 sz)), K)
                      else
                        Adiff
                          (if bool_decide (ety1 = ety0) then
                             Atyped (has_type_prop v ety1)
                               (Fclaim ety0 sz p (Ffill ety0 c p v (seqN 0 sz)), K)
                           else Agap)
                  | _ , _ =>
                      (* The complete machine: elements of an enumeration
                         type ([zero_init_val]). *)
                      Adiff
                        (match scalar_type ety , zero_init_val tu ety with
                         | Some (ety1, c) , Some v =>
                             if bool_decide (ety1 = ety0) then
                               Atyped (has_type_prop v ety1)
                                 (Fclaim ety0 sz p (Ffill ety0 c p v (seqN 0 sz)), K)
                             else Agap
                         (* Elements that are arrays: each element in order. *)
                         | None , _ =>
                             match drop_qualifiers ety with
                             | Tarray _ _ =>
                                 if bool_decide (erase_qualifiers ety = ety0) then
                                   Aclaim_array ety0 sz p
                                     (Feach tu ρ
                                        ((fun i => (p .[ ety0 ! Z.of_N i ], ety, Eimplicit_init ety))
                                           <$> seqN 0 sz)
                                        FreeTemps.id, K)
                                 else Agap
                             | _ => Agap
                             end
                         (* Elements that are pointers to members. *)
                         | Some (ety1, c) , None =>
                             match mptr_null ety with
                             | Some v =>
                                 if bool_decide (ety1 = ety0) then
                                   Atau (Fclaim ety0 sz p (Ffill ety0 c p v (seqN 0 sz)), K)
                                 else Agap
                             | None => Agap
                             end
                         end)
                  end
              | _ => Agap
              end
          | None => Agap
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
              if q_const cv then Adiff (Atau (Finit tu ρ (Tnamed cls) p e, KFinit_const cls p :: K)) else
              if is_vstruct σ cls then Adiff (plan_vctor tu ρ cls p cnd es K) else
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
                      else
                        (* The complete machine: also the parameters of [triv_param]
                           and [nontriv_param]. *)
                        Adiff
                          (if bool_decide (length ts = length es) && forallb (param_ok_c tu) ts
                           then
                             Aclaim_obj (Tnamed cls) p
                               (Fargs evaluation_order.nd tu ρ
                                  (map (fun '(t, e) => CIarg t e) (combine ts es)) nil
                                  (CallCFin fty (_global cnd) p ts), K)
                           else Agap)
                  | Some (ts, Ar_Variadic) =>
                      Adiff
                        (match va_call tu ts es with
                         | Some (its, va) =>
                             Aclaim_obj (Tnamed cls) p
                               (Fargs evaluation_order.nd tu ρ its nil
                                  (va (CallCFin fty (_global cnd) p ts)), K)
                         | None => Agap
                         end)
                  | _ => Agap
                  end
              | _ => Agap
              end
          | _ =>
              (* The complete machine: an array of class objects
                 ([wp_init_constructor_array]): the constructor call for each
                 element, in order. The temporaries of the call for one
                 element are destroyed before the next element
                 (<https://eel.is/c++draft/class.temporary#5>). *)
              Adiff
                (match decompose_type ty with
                 | (_, Tarray ety sz) =>
                     Aclaim_array (erase_qualifiers ety) sz p
                       (Feach tu ρ
                          ((fun i => (p .[ erase_qualifiers ety ! Z.of_N i ], ety,
                                      Eandclean (Econstructor cnd es ety))) <$> seqN 0 sz)
                          FreeTemps.id, K)
                 | _ => Agap
                 end)
          end
      (* The complete machine: the copy of an array, element by element
         ([wp_init_arrayloop_init]): the source one time, then the elements
         in order ([Farrloop]). *)
      | Ethrow ety _ init => Adiff (plan_throw tu ρ ety init K)
      | Erethrow => Adiff (plan_rethrow K)
      | Earrayloop_init oname src level _ init aty =>
          Adiff
            (match erase_qualifiers ty , array_elem (arr_init_type ty aty) , glval_cat src with
             | Tarray _ sz , Some ety , Some vc =>
                 Atau (Feval vc tu ρ src, KFarrloop_src tu ρ oname level ety p sz init :: K)
             | _ , _ , _ => Agap
             end)
      (* The complete machine: a union from an initializer list
         ([wp_init_initlist_union], [wp_union_initlist]): the storage becomes
         the union with the member [fld] active ([Fopen_union]), then the
         initialization of the member. cpp2v prints no initializer for an
         empty initializer list: C++ initializes the member from an empty
         initializer list ([dcl.init.aggr]/5), which is the value
         initialization for a member of scalar type or an array of scalars
         ([Eimplicit_init]). The rule of the logic leaves the member
         uninitialized there ([default_initialize]). *)
      | Einitlist_union fld oe _ =>
          Adiff
            (match decompose_type ty with
             | (cv, Tnamed cls) =>
                 if q_const cv then Atau (Finit tu ρ (Tnamed cls) p e, KFinit_const cls p :: K) else
                 match tu.(types) !! cls with
                 | Some (Gunion u) =>
                     match union_member u fld with
                     | Some (n, m) =>
                         let pf := p ,, _field (Field cls fld) in
                         Aclaim_obj (Tnamed cls) p
                           (Fopen_union cls (Some n) p
                              (Finitialize tu ρ m.(mem_type) pf
                                 (default (Eimplicit_init m.(mem_type)) oe)), K)
                     | None => Agap
                     end
                 | _ => Agap
                 end
             | _ => Agap
             end)
      (* This follows [wp_init_clean]. *)
      | Eandclean e => Atau (Finit tu ρ ty p e, KFinit_clean tu :: K)
      (* [wp_init_choice] *)
      | Echoice nil => Agap
      | Echoice (e :: nil) => Atau (Finit tu ρ ty p e, K)
      | Echoice (e :: es) => Achoice (Finit tu ρ ty p e, K) (Finit tu ρ ty p (Echoice es), K)
      (* This follows [wp_init_member_call] and [wp_init_operator_call]: as
         for [Ecall] ([Acheck_obj]), then [plan_imcall]. *)
      | Emember_call _ _ _ _ | Eoperator_call _ _ _ =>
          match decompose_type ty with
          | (cv, Tnamed cls) =>
              if q_const cv then Adiff (Atau (Finit tu ρ (Tnamed cls) p e, KFinit_const cls p :: K))
              else Acheck_obj (Tnamed cls) p (Ficall tu ρ p e, K)
          | _ => Agap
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
              if q_const cv then Adiff (Atau (Finit tu ρ (Tnamed cls) p e, KFinit_const cls p :: K))
              else Acheck_obj (Tnamed cls) p (fc, K)
          | _ , _ =>
              (* The complete machine: also the parameters of [triv_param]. *)
              Adiff
                (match decompose_type ty , plan_icall_c tu ρ f es p with
                 | (cv, Tnamed cls) , Some fc =>
                     if q_const cv then Atau (Finit tu ρ (Tnamed cls) p e, KFinit_const cls p :: K)
                     else Acheck_obj (Tnamed cls) p (fc, K)
                 | _ , _ => Agap
                 end)
          end
      (* This follows [wp_init_comma], [wp_init_condition] and
         [wp_init_explicit_cast]: the initialization of the object at [p]
         is the initialization by a subexpression. *)
      | Ecomma e1 e2 => Atau (Fdiscard tu ρ e1, KFinit_comma tu ρ ty p e2 :: K)
      | Eif tst th el _ =>
          Atau (Feval VCo tu ρ tst, KFinit_cond (type_of tst) tu ρ ty p th el :: K)
      (* This follows [wp_init_condition2]. *)
      | Eif2 n common tst th el _ =>
          plan_cond2_common tu ρ common (KFinit_cond2 tu ρ n ty p tst th el) K
      | Eexplicit_cast _ _ e => Atau (Finit tu ρ ty p e, K)
      (* The complete machine: [wp_init_cast_user], [wp_init_cast_ctor],
         [wp_init_implicit] and [wp_init_lambda]. The incomplete machine
         loops on these forms: no proof was made for them. *)
      | Ecast Cuser e | Ecast (Cctor _) e | Eimplicit e =>
          Adiff (Atau (Finit tu ρ ty p e, K))
      (* The complete machine: [wp_init_cast_noop]. The cast changes only the
         qualifiers of the type of the initializer; the constness of the
         object is that of [ty]. A cast to a [Trealigned] type states that
         the object has a lower alignment than its type. The storage at [p]
         has the alignment of its type: the machine does not model such an
         object. *)
      | Ecast (Cnoop t) e =>
          Adiff
            (match drop_qualifiers t with
             | Trealigned _ _ => Agap
             | _ => Atau (Finit tu ρ ty p e, K)
             end)
      | Elambda cls es =>
          Adiff (Atau (Finit tu ρ ty p (Einitlist es None (Tnamed cls)), K))
      (* The complete machine: [wp_init_string]. The array holds the code
         units of the literal, then zeros
         (<https://eel.is/c++draft/dcl.init.string>). *)
      | Estring chars lit_ct =>
          Adiff
            (match ty with
             | Tarray ct sz =>
                 match scalar_type ct , m_fit_to_array sz (literal_string.to_list_N chars) ,
                       m_char_literal σ (decompose_type ct).2 with
                 | Some (ety, c) , Some values , Some to_val =>
                     if ty_eq lit_ct ct then
                       Atau (Fclaim ety sz p
                               (Fstores ety c p (combine (seqN 0 sz) (to_val <$> values))), K)
                     else Agap
                 | _ , _ , _ => Agap
                 end
             | _ => Agap
             end)
      | _ => Agap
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
                  (* The complete machine: the object expression is a conversion to a
                     virtual base; the conversion gives the object ([KFvbcast]). The
                     machine does not check the condition of [class.cdtor]/4
                     ([vbase_invoke]). *)
                  | RVbase _ _ _, _ =>
                      Adiff
                        (match decompose_type (tqualified cv (Tnamed nm)) with
                         | (tq, Tnamed cls) =>
                             plan_mcall_fin tu ρ eo arrow obj fty es (CallVIFin tq cls fn fty p) K
                         | _ => Agap
                         end)
                  | _, _ => Agap
                  end
              | Static =>
                  plan_mcall_fin tu ρ eo arrow obj fty es
                    (CallSIFin fty (_global (resolve:=σ) fn) p) K
              end
          | None => Agap
          end
      (* The complete machine: a call through a pointer to member function. *)
      | Emember_call arrow (inr pf) obj es =>
          Adiff (plan_mptr_call tu ρ arrow obj pf es (fun fty => CallPIFin fty p) K)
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
                      else
                        (* The complete machine: also the parameters of [triv_param]. *)
                        Adiff
                          (if bool_decide (length ft.(ft_params) = length es) &&
                              negb (bool_decide (es = nil)) &&
                              forallb (param_ok_c tu) ft.(ft_params)
                           then
                             Atau (Fargs eo tu ρ (map (fun '(t, e) => CIarg t e) (combine ft.(ft_params) es))
                                     nil (CallGIFin fty (_global (resolve:=σ) fn) p ft.(ft_params)), K)
                           else Agap)
                  | Ar_Variadic =>
                      Adiff
                        (match va_call tu ft.(ft_params) es with
                         | Some (its, va) =>
                             Atau (Fargs eo tu ρ its nil
                                     (va (CallGIFin fty (_global (resolve:=σ) fn) p ft.(ft_params))), K)
                         | None => Agap
                         end)
                  end
              | None => Agap
              end
          | operator_impl.MFunc fn Direct fty0 =>
              match es with
              | eobj :: es =>
                  plan_mcall_fin tu ρ eo false eobj (normalize_type fty0) es
                    (CallMIFin (Tmember_func (type_of eobj) (normalize_type fty0))
                       (_global (resolve:=σ) fn) p) K
              | nil => Agap
              end
          | operator_impl.MFunc fn Virtual fty0 =>
              match es with
              | eobj :: es =>
                  match receiver_shape_of Virtual eobj, decompose_type (type_of eobj) with
                  | RPlain, (tq, Tnamed cls) =>
                      plan_mcall_fin tu ρ eo false eobj (normalize_type fty0) es
                        (CallVIFin tq cls fn (normalize_type fty0) p) K
                  (* The complete machine: the object expression is a conversion to a
                     virtual base; the conversion gives the object ([KFvbcast]). The
                     machine does not check the condition of [class.cdtor]/4
                     ([vbase_invoke]). *)
                  | RVbase _ _ _, _ =>
                      Adiff
                        (match decompose_type (type_of eobj) with
                         | (tq, Tnamed cls) =>
                             plan_mcall_fin tu ρ eo false eobj (normalize_type fty0) es
                               (CallVIFin tq cls fn (normalize_type fty0) p) K
                         | _ => Agap
                         end)
                  | _, _ => Agap
                  end
              | nil => Agap
              end
          | operator_impl.MFunc _ Static _ => Agap
          end
      | _ => Agap
      end.

    (** This follows [wp_array_init]. *)
    Definition plan_initlist (tu : translation_unit) (ρ : region) (ety : type) (p : ptr)
        (es : list Expr) (idx : Z) (free : FreeTemps.t) (K : list frame) : action :=
      match es with
      | nil => Atau (Fret (Rtemps free), K)
      | e :: es =>
          Atau (Finitialize tu ρ ety (p .[ erase_qualifiers ety ! idx ]) e,
                KFinitlist tu ρ ety p es idx free ::
                  parts_start tu true (p .[ erase_qualifiers ety ! idx ], ety) free K)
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
          (* The complete machine: a <<const>> object becomes mutable, then
             it is destroyed as an object of the class. *)
          if q_const cv then
            Adiff (Atau (Fconst (cQp.const 1) (cQp.mut 1) p (Tnamed cls),
                         KFthen (Ffree tu (FreeTemps.delete None (Tnamed cls) p)) :: K))
          else
          match class_dtor tu cls with
          | Some dn => Atau (Fcall (dtor_type cls) (_global dn) [p], KFdtor_ret (Tnamed cls) p :: K)
          | None =>
              (* The complete machine: a complete object of a class with
                 virtual bases ([wp_destroy_vstruct]), then the
                 deallocation of the storage. *)
              Adiff
                (if is_vstruct σ cls then
                   Atau (Fvdestroy tu cls p true, KFthen (Ffree_obj (Tnamed cls) p) :: K)
                 else Agap)
          end
      | _ => Agap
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
              match arr_norm qty with
              | Tarray ety sz =>
                  if scalar_type ety is Some _ then Atau (Ffree tu (arr_frees ety sz p), K)
                  else
                    (* The complete machine: elements that are not scalar
                       objects. *)
                    Adiff
                      (if is_va_list qty then Ava (VAunlist p) (fun _ => (Fret Rdone, K))
                       else Atau (Ffree tu (arr_frees ety sz p), K))
              (* A reference ([wp_destroy_val]): the machine frees its storage. *)
              | Tref t | Trv_ref t => Afree (Tref (erase_qualifiers t)) p (Fret Rdone, K)
              | _ => plan_destroy tu qty p K
              end
          end
      (* The complete machine: the group of the variable arguments of a call,
         then the arguments. *)
      | FreeTemps.delete_va va p =>
          Adiff
            (Ava (VAfree p) (fun _ =>
               (Ffree tu (FreeTemps.seqs_rev ((fun '(t, q) => FreeTemps.delete None t q) <$> va)), K)))
      (* The complete machine: the place of a lifetime-extended temporary
         ([ext_mark]). Clang and GCC do not destroy some of these temporaries
         in the unwinding: the second choice. *)
      | FreeTemps.release ty p _ =>
          Adiff
            (match ext_unwind false p K with
             | Some K' => Achoice (Ffree tu (FreeTemps.delete None ty p), K') (Fret Rdone, K')
             | None => Atau (Fret Rdone, K)
             end)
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
      | _ , _ =>
          (* The complete machine: an array whose elements are not scalar
             objects, with an initializer. *)
          Adiff
            (match decompose_type qty , init with
             | (_, Tarray ety sz) , Some e =>
                 (* A <<va_list>>: its value is indeterminate. *)
                 if is_va_list qty then
                   if negb (va_default_init e) then Agap else
                   Ava VAlist (fun v =>
                     match v with
                     | Vptr p => (Fret (Renv (Rbind x p ρ) (FreeTemps.delete (Some x) qty p)), K)
                     | _ => (Fgap, K)
                     end)
                 else
                 if bool_decide (0 < sz)%N then
                   Aalloc_array (erase_qualifiers ety) sz (fun p =>
                     let ρ' := Rbind x p ρ in
                     (Finitialize tu ρ' qty p e,
                      KFdecl tu ρ' (FreeTemps.delete (Some x) qty p) :: K))
                 else Agap
             | _ , _ => Agap
             end)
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
      | None => Agap
      end.

    (** The configuration after the declaration of the variable [nm] with
        static storage duration and block scope, of type [ty], in the
        initialization state [st] ([wp_decl] for [Dinit]). Not initialized:
        the state changes, then the initialization runs, then the state
        changes again ([KFstatic]). Without an initializer, a scalar object
        keeps the value of the zero initialization. In initialization: the
        control enters the declaration again while the variable is
        initialized, which is undefined behavior ([stmt.dcl]/3); no
        configuration. *)
    Definition static_next (tu : translation_unit) (ρ : region) (nm : name) (ty : type)
        (init : option Expr) (st : static_state) (K : list frame) : option cfg :=
      match st with
      | SSdone => Some (Fret (Renv ρ FreeTemps.id), K)
      | SSrunning => None
      | SSnone =>
          let p := _global (resolve:=σ) nm in
          Some (Fstatic_set nm SSrunning
                  (match init with
                   | Some e =>
                       match ref_type ty with
                       | Some (t, rv) => Finitref tu ρ t rv p e
                       | None => Finitialize tu ρ ty p e
                       end
                   | None =>
                       match scalar_type ty , array_scalar ty with
                       | Some _ , _ => Fret (Rtemps FreeTemps.id)
                       | _ , Some (ety, _, sz) => Fclaim ety sz p (Fret (Rtemps FreeTemps.id))
                       | _ , _ => Fgap
                       end
                   end),
                KFstatic nm ρ :: K)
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
                  if c then Agap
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
                      if c then Agap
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
      (* The complete machine: a structured binding declaration
         ([wp_decl]): the declaration of the object with the name [x], which
         the program cannot write, then the bindings ([KFbindings]). *)
      | Ddecompose init x ds =>
          Adiff (Atau (Fdecl tu ρ (Dvar x (decltype_of_expr init) (Some init)),
                       KFbindings tu ρ ds :: K))
      (* The complete machine: the declaration of a variable with static
         storage duration and block scope ([wp_decl]): the initialization
         runs only if the variable is not initialized ([static_next]). *)
      | Dinit _ nm ty init =>
          Adiff (Amem (fun m c' => exists st,
                         mem_static σ m nm st /\ static_next tu ρ nm ty init st K = Some c'))
      | _ => Agap
      end.

    (** The bindings of a structured binding declaration
        ([wp_destructure]): a variable ([Bvar]), as [Dvar]; or a name for
        the glvalue of an expression ([Bbind]). *)
    Definition plan_bindings (tu : translation_unit) (ρi : region) (ds : list BindingDecl)
        (ρ : region) (free : FreeTemps.t) (K : list frame) : action :=
      match ds with
      | nil => Atau (Fret (Renv ρ free), K)
      | Bvar x ty init :: ds =>
          Atau (Fdecl tu ρi (Dvar x ty (Some init)), KFbvar tu ρi x ds ρ free :: K)
      | Bbind x ty init :: ds =>
          match (if complete then ref_type ty else None) with
          (* A member of reference type: an expression that uses the name
             [x] loads a reference ([Evar] at a reference type). Thus the
             machine declares a reference to the glvalue. *)
          | Some (t, _) =>
              Atau (Fdecl tu ρi (Dvar x (Tref t) (Some init)), KFbvar tu ρi x ds ρ free :: K)
          | None =>
              match glval_cat init with
              | Some vc => Atau (Feval vc tu ρi init, KFbbind tu ρi x ds ρ free :: K)
              | None => Agap
              end
          end
      end.

    Definition plan_stmt (tu : translation_unit) (ρ : region) (s : Stmt)
        (K : list frame) : action :=
      match s with
      | Sseq ss => Atau (Fblock tu ρ ss, K)
      | Sexpr e => Atau (Fdiscard tu ρ e, KFexpr tu :: K)
      | Sattr _ s => Atau (Fexec tu ρ s, K)
      (* This follows [wp_try]: the incomplete machine has no exceptions,
         thus the handlers do not run. The complete machine keeps the
         handlers in a frame ([try_frames]). *)
      | Stry _ s hs => Atau (Fexec tu ρ s, try_frames tu ρ hs K)
      (* The complete machine: a declaration that is not an item of a block,
         for example the branch of an <<if>>. The branch is a block
         ([stmt.select]/2, [stmt.iter]/2). *)
      | Sdecl _ => Adiff (Atau (Fblock tu ρ [s], K))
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
          | _ => Agap
          end
      (* This follows [wp_return]: the machine destroys the temporaries of
         the operand after it initializes the result object, so it drops the
         [Eandclean] of the operand. *)
      | Sreturn (Some e) =>
          let rty := get_return_type ρ in
          let e := match e with Eandclean e => e | e => e end in
          match scalar_type rty with
          | Some (ty, _) =>
              Aalloc ty (fun p => (Finitialize tu ρ rty p e, KFreturn tu p :: K))
          | None => plan_return_other tu ρ rty e K
          end
      | Sbreak => Atau (Fret (Rstmt Break), K)
      | Scontinue => Atau (Fret (Rstmt Continue), K)
      (* A label has no effect when the statement is reached in sequence
         ([wp_labeled]). *)
      | Slabeled _ s => Atau (Fexec tu ρ s, K)
      (* This follows [wp_goto]. The statement ends with [Goto l]; the
         frames of the blocks find the target ([KFseq], [KFlabels]). *)
      | Sgoto l => if goto_found l K then Atau (Fret (Rstmt (Goto l)), K) else Agap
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
              | Some cases =>
                  Atau (Feval VCo tu ρ e,
                        KFswitch (type_of e) tu ρ cases :: switch_frames tu ρ b K)
              | None => Agap
              end
          end
      (* The complete machine: a body that is one statement is a block of
         that statement. *)
      | Sswitch init decl e s => Adiff (Atau (Fexec tu ρ (Sswitch init decl e (Sseq [s])), K))
      (* The complete machine: [Sreturn_nrvo x e] without copy elision. The
         expression [e] is the constructor call that an implementation may
         elide (<https://eel.is/c++draft/class.copy.elision#1.1>). The
         machine does not elide it: the statement is [return e;]. *)
      | Sreturn_nrvo _ e => Adiff (Atau (Fexec tu ρ (Sreturn (Some e)), K))
      | _ => Agap
      end.

    (** This follows [wp_block]. The frame of the labels of a statement is
        under the statements that follow it ([label_frames]). *)
    Definition plan_block (tu : translation_unit) (ρ : region) (ss : list Stmt)
        (K : list frame) : action :=
      match ss with
      | nil => Atau (Fret (Rstmt Normal), K)
      | s :: ss' =>
          match stmt_decl s with
          | Some ds => Atau (Fdecls tu ρ ds 1, KFdecl_block tu ss' :: label_frames tu ρ s ss' K)
          | None => Atau (Fexec tu ρ s, KFseq tu ρ ss' :: label_frames tu ρ s ss' K)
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
            | _ => (Fgap, K)
            end)
      | _ =>
          Amem (fun mm c' => mem_ref σ mm (erase_qualifiers ty) pf /\
                             c' = (Fret (Rloc pf free), K))
      end.

    (** The result of the comparison of two pointers to members
        ([mptr_eq]): the result, each result (the standard does not specify
        it), or a case that the machine does not model. *)
    Variant mptr_cmp : Set := MCis (b : bool) | MCany (b : bool) | MCgap.

    (** [<<&cls::m>>] is a pointer to a virtual member function. *)
    Definition mptr_virtual (cls : globname) (m : atomic_name) : bool :=
      match glob_def σ cls ≫= nv_struct_of with
      | Some st => bool_decide (is_Some (list_get (Nscoped cls m) st.(s_virtuals)))
      | None => false
      end.

    (** The comparison of two pointers to members of one class
        ([expr.eq]/5). The comparison with a pointer to a virtual member
        function is unspecified ([MCany]: the first result is that of the
        Itanium C++ ABI). The machine has a gap for:
        - two member functions of a union: by the text of the standard they
          are equal, but Clang and GCC give different addresses;
        - two data members of a class with the same offset (a GNU extension:
          arrays without elements). *)
    Definition mptr_eq (cls : globname) (o1 o2 : option atomic_name) : mptr_cmp :=
      let is_union := if glob_def σ cls is Some (Gunion _) then true else false in
      match o1 , o2 with
      | None , None => MCis true
      | None , Some _ | Some _ , None => MCis false
      | Some m1 , Some m2 =>
          let same := bool_decide (m1 = m2) in
          match fn_quals m1 , fn_quals m2 with
          | Some _ , Some _ =>
              if mptr_virtual cls m1 || mptr_virtual cls m2 then MCany same
              else if same then MCis true
              else if is_union then MCgap else MCis false
          | None , None =>
              if same || is_union then MCis true
              else match offset_of σ cls m1 , offset_of σ cls m2 with
                   | Some z1 , Some z2 => if bool_decide (z1 = z2) then MCgap else MCis false
                   | _ , _ => MCgap
                   end
          | _ , _ => MCgap
          end
      end.

    (** The end [fin] of a call through a pointer to the member function [m]
        of [cls] ([CallPFin], [CallPIFin]), when the machine has the value of
        the pointer. A virtual function is called on the dynamic type of the
        object ([expr.call]/2). *)
    Fixpoint mptr_fin (cls : globname) (m : atomic_name) (fin : call_fin) : option call_fin :=
      match fn_quals m with
      | None => None
      | Some tq =>
          let fn : obj_name := Nscoped cls m in
          let mty fty := Tmember_func (tqualified tq (Tnamed cls)) fty in
          match fin with
          | CallPFin vc fty rty ts =>
              Some (if mptr_virtual cls m then CallVFin vc tq cls fn fty rty ts
                    else CallMFin vc (mty fty) (_global (resolve:=σ) fn) rty ts)
          | CallPIFin fty p ts =>
              Some (if mptr_virtual cls m then CallVIFin tq cls fn fty p ts
                    else CallMIFin (mty fty) (_global (resolve:=σ) fn) p ts)
          | CallVa vts fin => CallVa vts <$> mptr_fin cls m fin
          | _ => None
          end
      end.

    (** The operations on pointers to members. The use of a null pointer is
        undefined behavior ([expr.mptr.oper]/6). The class of the value is the
        static class of the object, because the machine does not model the
        conversions between pointers to members of different classes. *)
    Definition plan_mptr_apply (o : op2) (r1 r2 : res) (free : FreeTemps.t)
        (K : list frame) : action :=
      match o , r1 , r2 with
      | Omptr_eq neg , Rval (Vmember_ptr c1 o1) _ , Rval (Vmember_ptr c2 o2) _ =>
          let res b := (Fret (Rval (Vbool (xorb neg b)) free), K) in
          if bool_decide (c1 = c2) then
            match mptr_eq c1 o1 o2 with
            | MCis b => Atau (res b)
            | MCany b => Achoice (res b) (res (negb b))
            | MCgap => Agap
            end
          else Agap
      | Omptr_field cls ty , Rloc p _ , Rval (Vmember_ptr c om) _ =>
          if bool_decide (c = cls) then
            match om with
            | Some m => Atau (Fret (Rloc p free), KFmember cls m ty :: K)
            | None => Astuck
            end
          else Agap
      | Omptr_fun cls , Rloc p _ , Rval (Vmember_ptr c om) _ =>
          if bool_decide (c = cls) then
            match om , K with
            | None , _ => Astuck
            | Some m , KFargs eo tu ρ pending acc pos fin :: K =>
                match mptr_fin cls m fin with
                | Some fin => Atau (Fret (Rloc p free), KFargs eo tu ρ pending acc pos fin :: K)
                | None => Agap
                end
            | _ , _ => Agap
            end
          else Agap
      | _ , _ , _ => Agap
      end.

    Definition plan_apply2 (o : op2) (r1 r2 : res) (free : FreeTemps.t)
        (K : list frame) : action :=
      match o , r1 , r2 with
      | Obinop tu o t1 t2 t , Rval w1 _ , Rval w2 _ =>
          Amem (fun m c' => exists v',
            m_binop σ m tu o t1 t2 t w1 w2 v' /\
            c' = (Fret (Rval v' free), KFany_nan t :: K))
      | Oassign ty , Rloc p _ , Rval w _ =>
          match scalar_type ty with
          | Some (ty, _) => Astore ty false p w (Fret (Rloc p free), K)
          | None => Agap
          end
      | Oassign_op tu o sty from tl tr resT to , Rloc p _ , Rval w2 _ =>
          (* The read of an indeterminate value is undefined behavior. *)
          Aload sty p (fun w1 =>
            if read_checked sty && bool_decide (w1 = Vundef) then (Fstuck, K)
            else (Fret (Rval w1 1),
                  KFarith tu o from tl tr resT to w2 :: KFany_nan to ::
                  KFstore sty p (Rloc p free) :: K))
      | Oassign_ptr tu o sty t1 t2 , Rloc p _ , Rval w2 _ =>
          (* The read of an indeterminate value is undefined behavior. *)
          Aload sty p (fun w1 =>
            if read_checked sty && bool_decide (w1 = Vundef) then (Fstuck, K)
            else (Fret (Rval w1 1),
                  KFbinop1 tu o t1 t2 t1 w2 :: KFstore sty p (Rloc p free) :: K))
      | Obf_assign ty , Rbf p None _ , Rval w _ =>
          match scalar_type ty with
          | Some (ty, _) => Astore ty false p w (Fret (Rbf p None free), K)
          | None => Agap
          end
      | Obf_assign ty , Rbf p (Some d) _ , Rval w _ =>
          Atau (Fret (Rval w 1), KFbf_store p d (Rbf p (Some d) free) :: K)
      | Osubscript true ity t , rb , ri => plan_subscript ity t rb ri free K
      | Osubscript false ity t , ri , rb => plan_subscript ity t rb ri free K
      (* The complete machine: pointers to members. *)
      | (Omptr_eq _ | Omptr_field _ _ | Omptr_fun _) , _ , _ =>
          Adiff (plan_mptr_apply o r1 r2 free K)
      | _ , _ , _ => Agap
      end.

    (** The delivery of the result [r] to the frame [fr]. *)
    (** The complete object of the subobject at [p] with the identity path
        [path] ([with_complete_obj]): [c'] is [k] of its class and its
        location. The path starts with the class of the complete object.
        If the next class is a virtual base of it, the memory gives the
        object ([mem_vphase]); else the path gives the offset. *)
    Definition whole_obj (m : mem) (p : ptr) (path : list globname)
        (k : globname -> ptr -> cfg) (c' : cfg) : Prop :=
      match path with
      | md :: vb :: rest =>
          if bool_decide (vb ∈ class_vbases (genv_tu σ) md) then
            exists pd, mem_vphase σ m md vb (p ,, base_to_derived vb rest) pd /\ c' = k md pd
          else c' = k md (p ,, base_to_derived md (vb :: rest))
      | [md] => c' = k md p
      | nil => False
      end.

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
          else Agap
      | KFbf_store p d r , Rval (Vint z) _ =>
          (* The stored value is reduced to the width of the bit-field. *)
          if bf_ok σ d then
            Abf_store p d.(bfd_cls) d.(bfd_info).(bf_run) d.(bfd_field)
              (bitfield.trunc d.(bfd_info).(bf_signed) d.(bfd_info).(bf_width) z) (Fret r, K)
          else Agap
      (* A raw byte ([Vraw]) that represents an integer is not supported. *)
      | KFbf_store _ _ _ , Rval _ _ => Agap
      | KFl2r ty , Rloc p free =>
          (* The lvalue-to-rvalue conversion of an indeterminate value is
             undefined behavior. *)
          Aload ty p (fun w =>
            if read_checked ty && bool_decide (w = Vundef) then (Fstuck, K)
            else (Fret (Rval w free), K))
      | KFunop tu o t1 t , Rval w free =>
          Apure (fun c' => exists v',
            m_unop σ tu o t1 t w v' /\ c' = (Fret (Rval v' free), KFany_nan t :: K))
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
      | KFbf_discard , Rbf _ _ free => Atau (Fret (Rtemps free), K)
      | KFaddrof , Rloc p free => Atau (Fret (Rval (Vptr p) free), K)
      (* [expr.unary.op]/1: the indirection through a pointer that does not
         point to an object is undefined behavior (no step), also without
         an access. *)
      | KFderef ty , Rval (Vptr p) free =>
          Amem (fun m c' => mem_ref σ m ty p /\ c' = (Fret (Rloc p free), K))
      | KFcond vc ty tu ρ th el , Rval w free =>
          truth σ ty w (fun b =>
            (Feval vc tu ρ (if b then th else el), KFaddfree free :: K))
      | KFcond2 vc tu ρ n tst th el , Rloc p free1 =>
          let ρ' := Rbind (localname.opaque n) p ρ in
          Atau (Feval VCo tu ρ' tst, KFcond2_br vc (type_of tst) tu ρ' th el free1 :: K)
      | KFcond2_br vc tty tu ρ th el free1 , Rval w free2 =>
          truth σ tty w (fun b =>
            (Feval vc tu ρ (if b then th else el), KFaddfree (free2 >*> free1)%free :: K))
      (* The end of a full-expression. If it initializes a scalar object or a
         reference, the complete machine does the initialization before it
         destroys the temporaries ([intro.execution]/5,
         [class.temporary]/4). *)
      | KFclean tu , Rval v free =>
          let a := Atau (Ffree tu free, KFret (Rval v 1) :: K) in
          if complete then
            match K with
            | (KFinit_store _ _ _ as fr) :: K =>
                Atau (Fret (Rval v 1), fr :: KFinit_addfree free :: KFinit_clean tu :: K)
            | _ => a
            end
          else a
      | KFclean tu , Rloc p free =>
          let a := Atau (Ffree tu free, KFret (Rloc p 1) :: K) in
          if complete then
            match K with
            | (KFinit_ref _ _ as fr) :: K =>
                Atau (Fret (Rloc p 1), fr :: KFinit_addfree free :: KFinit_clean tu :: K)
            | _ => a
            end
          else a
      | KFinit_clean tu , Rtemps free =>
          let c := (Ffree tu free, KFret (Rtemps 1) :: K) in
          (* The complete machine: a variable with static storage duration is
             initialized before the destruction of the temporaries
             ([stmt.dcl]/3). *)
          if complete then
            match K with
            | KFstatic nm _ :: _ => Astatic_set nm SSdone c
            (* A discarded prvalue: its object is a temporary too, and it is
               destroyed first. *)
            | KFtemp _ _ :: _ => Atau (Fret (Rtemps free), K)
            | _ => Atau c
            end
          else Atau c
      | KFinit_comma tu ρ ty p e2 , Rtemps free1 =>
          Atau (Finit tu ρ ty p e2, KFinit_addfree free1 :: K)
      | KFinit_cond tty tu ρ ty p th el , Rval w free =>
          truth σ tty w (fun b =>
            (Finit tu ρ ty p (if b then th else el), KFinit_addfree free :: K))
      | KFinit_cond2 tu ρ n ty p tst th el , Rloc p' free1 =>
          let ρ' := Rbind (localname.opaque n) p' ρ in
          Atau (Feval VCo tu ρ' tst, KFinit_cond2_br (type_of tst) tu ρ' ty p th el free1 :: K)
      | KFinit_cond2_br tty tu ρ ty p th el free1 , Rval w free2 =>
          truth σ tty w (fun b =>
            (Finit tu ρ ty p (if b then th else el), KFinit_addfree (free2 >*> free1)%free :: K))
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
      | KFany_nan ty , Rval w free =>
          Apure (fun c' => exists v',
            m_any_nan σ ty w v' /\ c' = (Fret (Rval v' free), K))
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
                 | None => (Fgap, K)
                 end)
      (* A failed cast to a reference throws <<std::bad_cast>>
         ([expr.dynamic.cast]/10). The machine has no exceptions: it loops. *)
      | KFdyncast_loc src target , Rloc p free =>
          Amem (fun m c' => exists mdc,
            mdc <> nil /\ mem_derivation σ m p src mdc /\
            c' = match dyncast_res mdc (Some target) with
                 | Some (Some off) => (Fret (Rloc (p ,, off) free), K)
                 | _ => (Fgap, K)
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
                     else (Fgap, K)
                 | nil => (Fgap, K)
                 end)
      | KFinit_store ty c p , Rval w free =>
          Astore ty c p w (Fret (Rtemps free), K)
      (* This follows [wp_operand_new]: a null pointer is not supported
         (the machine loops); else the object, then its initialization.
         Without an initializer, the default initialization of a scalar has
         no effect. *)
      | KFnew tu ρ aty oinit , Rval (Vptr ps) free =>
          if bool_decide (ps = nullptr) then Agap else
          Anew aty ps (fun pobj =>
            match oinit with
            | Some e =>
                (Finitialize tu ρ aty pobj e,
                 KFnew_ret pobj free :: new_storage AKnew ps (size_of σ aty) (aty, pobj) K)
            | None => (Fret (Rtemps FreeTemps.id), KFnew_ret pobj free :: K)
            end)
      | KFnew_ret pobj free , Rtemps free' =>
          Atau (Fret (Rval (Vptr pobj) (free' >*> free)), K)
      (* The binding of a reference to an invalid location is undefined
         behavior (no step). *)
      | KFstmt_expr , _ => Adiff (Atau (Fret r, K))
      | KFva_start va , Rval (Vptr ap) free =>
          Ava (VAstart (call_depth K) ap va) (fun _ => (Fret (Rval Vvoid free), K))
      | KFva_arg param ty , Rval (Vptr ap) free =>
          Ava (VAarg (call_depth K) param ap ty) (fun v => (Fret (Rval v free), K))
      | KFinit_ref ty p , Rloc p' free =>
          Amem (fun m c' => mem_ref σ m ty p' /\
                            c' = (Fret (Rval (Vptr p') free), KFinit_store (Tref ty) false p :: K))
      | KFtemp ty p , Rtemps free =>
          Atau (Fret (Rloc p (FreeTemps.delete None ty p >*> free)), K)
      (* A lifetime-extended temporary. An automatic one is destroyed with
         the variable of its declaration; the machine has no step if the
         expression is not in the initializer of a declaration. One with
         static or thread storage duration is not destroyed: the machine
         does not model the end of the program or of a thread. *)
      | KFext ty p owner , Rtemps free =>
          let or_early c :=
            if ext_early false K
            then Achoice c (Fret (Rloc p (FreeTemps.delete None ty p >*> free)), K)
            else Atau c in
          match owner with
          | temp_owner.Automatic =>
              match attach_ext (FreeTemps.delete None ty p) K with
              | Some K' => or_early (Fret (Rloc p (ext_mark ty p >*> free)), K')
              | None => Agap
              end
          | temp_owner.Static | temp_owner.Thread => or_early (Fret (Rloc p free), K)
          | temp_owner.Member => Agap
          end
      | KFinitlist tu ρ ety p es idx free , Rtemps free' =>
          Atau (Finitlist tu ρ ety p es (Z.succ idx) (free' >*> free), parts_done free' K)
      | KFincdec tu o sty t ity pre , Rloc p free =>
          (* The read of an indeterminate value is undefined behavior. *)
          Aload sty p (fun w =>
            if read_checked sty && bool_decide (w = Vundef) then (Fstuck, K)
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
            if read_checked sty && bool_decide (w = Vundef) then (Fstuck, K)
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
      | KFdealloc tu r , Rtemps free => Atau (Ffree tu free, KFthen (Fret r) :: K)
      | KFexpr tu , Rtemps free =>
          Atau (Ffree tu free, KFret (Rstmt Normal) :: K)
      | KFif ty tu ρ thn els , Rval w free =>
          truth σ ty w (fun b =>
            (Ffree tu free, KFthen (Fexec tu ρ (if b then thn else els)) :: K))
      | KFseq tu ρ ss , Rstmt rt =>
          match rt with
          | Normal => Atau (Fblock tu ρ ss, K)
          (* A jump forward to a statement in the rest of this block
             ([Kblock]); else the <<goto>> leaves the block. *)
          | Goto l =>
              match jump_block tu ρ l ss K with
              | Some c => Atau c
              | None => Atau (Fret (Rstmt rt), K)
              end
          | _ => Atau (Fret (Rstmt rt), K)
          end
      | KFdecls tu ds acc , Renv ρ free =>
          Atau (Fdecls tu ρ ds (free >*> acc), K)
      | KFdecl tu ρ free , Rtemps frees =>
          Atau (Ffree tu frees, KFret (Renv ρ free) :: K)
      | KFdecl_ext tu ρ free ext , Rtemps frees =>
          Atau (Ffree tu frees, KFret (Renv ρ (ext_free free ext)) :: K)
      | KFdecl_block tu ss , Renv ρ free =>
          Atau (Fblock tu ρ ss, KFscope tu free :: K)
      | KFscope tu free , Rstmt rt =>
          match rt with
          | ReturnNRVO _ _ => Agap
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
            c' = (Fblock tu ρ x.2, K))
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
                  if q_const (take_qualifiers ret) then
                    (* The complete machine: <<const void>> is as <<void>>. *)
                    Adiff
                      (Aalloc Tvoid (fun p => (Fret Rdone, KFcallee ret (ReturnVal p) :: K)))
                  else Aalloc Tvoid (fun p => (Fret Rdone, KFcallee ret (ReturnVal p) :: K))
              | _ => Astuck
              end
          | _ => Astuck
          end
      | KFbind ts args ρ consts body ret , Rdone =>
          Atau (Fbind ts args ρ consts body ret, K)
      | KFmutables consts , Rdone => Atau (Fmutables consts, K)
      | KFagg_ident tu ρ cls p items , Rtemps free =>
          Aident IOinit cls p (Feach tu ρ items free, KFno_unwind :: K)
      | KFthen_ret r , Rtemps _ => Atau (Fret r, K)
      | KFinit_const cls p , Rtemps free =>
          Atau (Fconst (cQp.mut 1) (cQp.const 1) p (Tnamed cls), KFret (Rtemps free) :: K)
      (* Function calls: the caller side. *)
      | KFfunptr , Rval (Vptr fp) free => Atau (Fret (Rloc fp free), K)
      | KFargobj p , Rtemps free => Atau (Fret (Rloc p free), K)
      | KFargcls ty p , Rtemps free =>
          Atau (Fret (Rloc p (FreeTemps.delete None ty p >*> free)), K)
      | KFargs eo tu ρ pending acc n fin , Rloc p free =>
          Atau (Fargs eo tu ρ pending ((n, p, free) :: acc) fin, K)
      | KFcall_ret tu vc rty ifree free , Robj r =>
          Atau (Ffree tu ifree, KFret (Robj r) :: KFrecv vc rty free :: K)
      (* This follows [init_receive]: the result object is the object at
         [p]. The callee constructs the result at [p] ([ret_slot]), thus
         the check always holds. *)
      | KFinit_ret tu p ifree free , Robj r =>
          if bool_decide (r = p) then Atau (Ffree tu ifree, KFret (Rtemps free) :: K)
          else Agap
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
                | _ => (Fgap, K)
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
          Atau (Feach tu ρ items (free' >*> free), parts_done free' K)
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
                  | None =>
                      (* The complete machine: a class of [struct_ok_c]. *)
                      Adiff
                        (if struct_ok_c st then
                           Atau (Fdmembers cls p (dtor_items_c σ cls st), KFcallee Tvoid Normal :: K)
                         else Agap)
                  end
              | _ => Agap
              end
          | _ => Astuck
          end
      | KFdtor_ret ty p , Robj r => Afree_obj ty p (Fret Rdone, KFfree_ret Tvoid r Rdone :: K)
      | KFdmember cls p flds , Robj r => Afree Tvoid r (Fdmembers cls p flds, K)
      (* A delete-expression ([wp_delete_obj]): a null pointer has no effect,
         or only the deallocation function runs ([null_dealloc]).
         Else the deletion of the object ([delete_cfg]). For
         a class with a virtual destructor, the object is the most-derived
         object, which the machine reads from the memory, as for a virtual
         call ([plan_vcall]); no derivation is undefined behavior (no
         step). *)
      | KFdelete tu global fn ty , Rval (Vptr p) free =>
          let done := Rval Vundef free in
          if bool_decide (p = nullptr) then
            match null_dealloc global fn ty done K with
            | Some c => Achoice (Fret done, K) c
            | None => Atau (Fret done, K)
            end
          else
          let destroy (t : type) (q : ptr) : cfg := delete_cfg tu global fn t q done K in
          match drop_qualifiers ty with
          | Tnamed cls =>
              match tu.(types) !! cls with
              | Some (Gstruct st) =>
                  if has_virtual_dtor st then
                    Amem (fun m c' => exists path,
                      path <> nil /\ mem_derivation σ m p cls path /\
                      match get_impl (σ:=σ) cls path st.(s_dtor) with
                      | Some (_, impl, off) =>
                          c' = destroy (tqualified (take_qualifiers ty) (Tnamed impl)) (p ,, off)
                      | None =>
                          whole_obj m p path
                            (fun md pd => destroy (tqualified (take_qualifiers ty) (Tnamed md)) pd) c'
                      end)
                  else Atau (destroy ty p)
              (* A class with virtual bases. Without a virtual destructor,
                 the object is a complete object. *)
              | Some (Gvstruct vs) =>
                  if has_virtual_dtor vs.(vs_struct) then
                    Amem (fun m c' => exists path,
                      path <> nil /\ mem_derivation σ m p cls path /\
                      whole_obj m p path
                        (fun md pd => destroy (tqualified (take_qualifiers ty) (Tnamed md)) pd) c')
                  else Atau (destroy ty p)
              (* A union has no virtual functions ([class.union]/4). *)
              | Some (Gunion _) => Atau (destroy ty p)
              | _ => Agap
              end
          | _ => if scalar_type ty is Some _ then Atau (destroy ty p) else Agap
          end
      (* A new-expression for an array, after the bound. A negative bound
         throws an exception ([expr.new]/8), which the machine does not
         model. *)
      | KFnew_bound tu ρ new_fn es alloc pa aty oinit , Rval (Vint n) free =>
          if bool_decide (n < 0)%Z then Agap
          else plan_new_arr tu ρ new_fn es alloc pa aty (Z.to_N n) oinit free K
      (* After the allocation function: the array, then its initialization.
         Without an initializer, the elements of scalar type stay
         uninitialized; the program gets them ([Fclaim]). *)
      | KFnew_arr tu ρ arr ov alloc oinit free0 , Rval (Vptr ps) free =>
          if bool_decide (ps = nullptr) then Agap else
          Anew arr (array_at ov ps) (fun pobj =>
            ((if alloc then id else Fend_new ENplaced arr pobj)
             match oinit with
             | Some e => Finitialize tu ρ arr pobj e
             | None =>
                 match arr with
                 | Tarray ety cnt =>
                     match scalar_type ety with
                     | Some (sty, false) => Fclaim sty cnt pobj (Fret (Rtemps FreeTemps.id))
                     | _ => Fgap
                     end
                 | _ => Fgap
                 end
             end,
             KFnew_ret pobj (free >*> free0) ::
               new_storage AKnew_array ps ((fun n => ov + n)%N <$> size_of σ arr) (arr, pobj) K))
      (* A delete-expression for an array ([wp_delete_obj] at the type
         [Tincomplete_array ety]): a null pointer has no effect. Else the
         pointer must be an array that a new-expression created with this
         element type; the memory gives its length ([mem_new_array]; no
         such array is undefined behavior, no step). Then the deletion of
         the array ([delete_arr_cfg]). *)
      | KFdelete_arr tu global fn ety , Rval (Vptr p) free =>
          let done := Rval Vundef free in
          if bool_decide (p = nullptr) then Atau (Fret done, K) else
          Amem (fun m c' => exists n,
            mem_new_array σ m ety p n /\ c' = delete_arr_cfg tu global fn ety n p done K)
      (* The conversion of a pointer to an integer type: the address of the
         pointer ([pinned_ptr]), then the conversion to the type. *)
      | KFptr2int sz sgn , Rval (Vptr p) free =>
          Apure (fun c' => exists va,
            ptr_vaddr (σ:=σ) p = Some va /\
            c' = (Fret (Rval (Vint (match sgn with
                                    | Signed => to_signed (int_rank.bitsize (genv_abi σ) sz)
                                    | Unsigned => trim (int_rank.bitsN (genv_abi σ) sz)
                                    end (Z.of_N va))) free), K))
      (* [Earrayloop_init]: the index variable, the names for the source and
         for the index, the storage of the elements, then the elements. *)
      | KFarrloop_src tu ρ oname level ety trg sz init , Rloc p free =>
          Aalloc (abi.size_t_type tu.(abi)) (fun idxp =>
            (Fclaim (erase_qualifiers ety) sz trg
               (Farrloop tu
                  (Rbind (localname.opaque oname) p
                     (Rbind (localname.arrayloop_index level) idxp ρ))
                  ety trg init idxp (seqN 0 sz) free), K))
      | KFarrloop tu ρ ety trg init idxp ixs free , Rtemps free' =>
          Atau (Ffree tu free',
                KFthen (Farrloop tu ρ ety trg init idxp ixs free) ::
                  parts_done FreeTemps.id K)
      (* Classes with virtual bases. *)
      | KFvb_inits tu ρ items , Rtemps free =>
          Atau (Ffree tu free, KFthen (Fvb_inits tu ρ items) :: K)
      (* The virtual bases have their own identity at the start of the
         constructor ([wp_resettle_vbases]); after it, they are settled for
         the class ([KFvb_enter]). *)
      | KFvb_call tu cls fty cnd this ps ifree free , Rdone =>
          Avb_ident false cls this
            (Fcall fty (_global cnd) (this :: ps),
             KFcall_ret tu VCo Tvoid ifree free :: KFdiscard :: KFvb_enter cls this :: K)
      | KFvb_enter cls p , Rtemps free => Avb_ident true cls p (Fret (Rtemps free), K)
      (* The conversion to a virtual base. A null pointer converts to a null
         pointer. No location in the memory is undefined behavior (no
         step). *)
      | KFvbcast derived vb ty true , Rval (Vptr p) free =>
          if bool_decide (p = nullptr) then Atau (Fret (Rval (Vptr nullptr) free), K)
          else
            Amem (fun m c' => exists pvb,
              mem_vbase σ m derived vb p pvb /\ c' = (Fret (Rval (Vptr pvb) free), K))
      | KFvbcast derived vb ty false , Rloc p free =>
          Amem (fun m c' => exists pvb,
            mem_vbase σ m derived vb p pvb /\ mem_ref σ m ty pvb /\
            c' = (Fret (Rloc pvb free), K))
      (* The end of the destructor of a class with virtual bases: the
         fields and the non-virtual bases ([vdtor_items]); then the virtual
         bases get their own identity ([wp_resettle_vbases]). *)
      | KFvdtor cls p , Rstmt rt =>
          match rt with
          | Normal | ReturnVoid =>
              match (genv_tu σ).(types) !! cls with
              | Some (Gvstruct vs) =>
                  Atau (Fdmembers cls p (vdtor_items cls vs.(vs_struct)),
                        KFthen (Fvb_ident false cls p (Fret Rdone)) :: KFcallee Tvoid Normal :: K)
              | _ => Agap
              end
          | _ => Astuck
          end
      | KFvdtor_ret tu cls p vbs , Robj r => Afree Tvoid r (Fvb_dtors tu cls p vbs, K)
      (* A <<goto>> to a label in a statement that the block went past
         ([Kpast]): the jump goes into the statements from that one. *)
      | KFlabels tu ρ ls ss , Rstmt rt =>
          match rt with
          | Goto l =>
              if is_label l ls then Atau (Fexec tu ρ (Sseq (Sgoto l :: ss)), K)
              else Atau (Fret (Rstmt rt), K)
          | _ => Atau (Fret (Rstmt rt), K)
          end
      (* A structured binding declaration. *)
      | KFbindings tu ρ ds , Renv ρi free => Atau (Fbindings tu ρi ds ρ free, K)
      | KFbvar tu ρi x ds ρ free , Renv ρ1 free1 =>
          match get_location ρ1 x with
          | Some p => Atau (Fbindings tu ρi ds (Rbind x p ρ) (free1 >*> free), K)
          | None => Agap
          end
      | KFbbind tu ρi x ds ρ free , Rloc p free1 =>
          Atau (Fbindings tu ρi ds (Rbind x p ρ) (free1 >*> free), K)
      (* The end of the initialization of a variable with static storage
         duration and block scope. Its temporaries are those of the
         declaration. *)
      | KFstatic nm ρ , Rtemps free =>
          Astatic_set nm SSdone (Fret (Renv ρ free), K)
      (* The end of the destructor of a union: the end of the union object.
         The destructor does not destroy the active member
         ([class.dtor]/14). *)
      | KFdtor_union cls p , Rstmt rt =>
          match rt with
          | Normal | ReturnVoid =>
              Aclose_union cls p (Fret Rdone, KFcallee Tvoid Normal :: K)
          | _ => Astuck
          end
      (* Exceptions. The end of the initialization of the exception object:
         its temporaries are destroyed in the unwinding. *)
      | KFthrow tu ty p , Rtemps free =>
          if can_unwind tu then Atau (Funwind tu ty p false free, K) else Agap
      | KFunwind tu ty p done free , (Rdone | Rstmt Normal) => Atau (Funwind tu ty p done free, K)
      | KFpart tu ps , Robj r => Afree Tvoid r (Fparts tu ps, K)
      | KFcatch tu s , Renv ρ free => Atau (Fexec tu ρ s, KFscope tu free :: K)
      (* The end of a handler: the exception object is destroyed, but not if
         another active handler has it ([except.throw]/4). *)
      | KFhandler tu ty p rethrow , Rstmt rt =>
          match rethrow , rt with
          | true , Normal => Atau (Funwind tu ty p false FreeTemps.id, K)
          | true , ReturnVoid =>
              Atau (Ffree tu (exn_release ty p K), KFcallee Tvoid Normal :: K)
          | _ , _ => Atau (Ffree tu (exn_release ty p K), KFret (Rstmt rt) :: K)
          end
      | (KFcast_ref | KFtry _ _ _ _ | KFnoexcept | KFctor _ _ | KFparts _ _ _ _ | KFnew_guard _ _ _ _
         | KFno_unwind) , r => Atau (Fret r, K)
      (* A result of the wrong kind for the frame: no step. *)
      | _ , _ => Astuck
      end.

    (** *** Function calls

        This follows [wp_func] ([logic/func.v]). The body of the function
        runs in the translation unit of the program ([genv_tu σ]). *)

    (** The program can replace the global allocation and deallocation
        functions ([replacement.functions]). A default function that is not
        replaced calls another one ([new.delete.single], [new.delete.array]):
        the function without the size, and the function for one object. If
        the program replaces that one, [runtime_forward] gives its call with
        the arguments [args] of the default function, whose parameters have
        the types [ts]. The machine does not model the default <<nothrow>>
        allocation functions then: they handle an exception. *)
    Definition replaced_call (n : obj_name) (args : list ptr) : option focus :=
      match (genv_tu σ).(symbols) !! n with
      | Some (Ofunction f) =>
          match f.(f_body) with
          | Some (Impl _) => Some (Fcall (type_of_value (Ofunction f)) (_global n) args)
          | _ => None
          end
      | _ => None
      end.

    Definition alloc_name (o : OverloadableOperator) (t : type) (al : bool) : obj_name :=
      Nglobal (Nop function_qualifiers.N o (t :: if al then [Talign_val_t] else nil)).

    (** The program replaces the allocation function for arrays ([arr]) or for
        one object, or, for arrays, the function that the default function
        for arrays calls. *)
    Definition replaced_new (arr al : bool) : bool :=
      let is_repl arr :=
        if replaced_call (alloc_name (OONew arr) (abi.size_t_type (genv_tu σ).(abi)) al) nil
             is Some _ then true else false in
      is_repl arr || is_repl false.

    (** The program replaces a global allocation or deallocation function. *)
    Definition replaced_any : bool :=
      let del arr al :=
        if replaced_call (alloc_name (OODelete arr) (Tptr Tvoid) al) nil
             is Some _ then true else false in
      existsb (fun al => replaced_new true al || del true al || del false al) [false; true].

    Definition runtime_forward (op : builtin_op) (ts : list type) (args : list ptr)
        : option focus :=
      let al := bool_decide (Talign_val_t ∈ ts) in
      let is_al (ta : type * ptr) := bool_decide (ta.1 = Talign_val_t) in
      let args' := firstn 1 args ++ (snd <$> List.filter is_al (combine ts args)) in
      let new arr := alloc_name (OONew arr) (abi.size_t_type (genv_tu σ).(abi)) al in
      let del arr := alloc_name (OODelete arr) (Tptr Tvoid) al in
      match op with
      | BOalloc ((AKnew | AKnew_array) as ak) =>
          let arr := if ak is AKnew_array then true else false in
          let fo :=
            match (if arr then replaced_call (new true) args' else None) with
            | Some fo => Some fo
            | None => replaced_call (new false) args'
            end in
          if bool_decide (length args = length args') then fo else (fun _ => Fgap) <$> fo
      | BOdealloc ((AKnew | AKnew_array) as ak) sized =>
          let arr := if ak is AKnew_array then true else false in
          let fo :=
            match (if arr then replaced_call (del true) args' else None) with
            | Some fo => Some fo
            | None => replaced_call (del false) args'
            end in
          match sized , args with
          (* The size must be that of the allocation ([new.delete.single],
             [new.delete.array]). The machine does not know it if the
             program replaces the allocation function. *)
          | true , pp :: psz :: _ =>
              if replaced_new arr al then fo else Fforward ak pp psz <$> fo
          | _ , _ => fo
          end
      | _ => None
      end.

    (** The effect of a default deallocation function that calls no function
        of the program. If the program replaces the allocation function, the
        storage can be of the family of <<operator new>> also for arrays, and
        its size can be another one than the size argument. *)
    Definition runtime_op (op : builtin_op) (ts : list type) : builtin_op :=
      match op with
      | BOdealloc ((AKnew | AKnew_array) as ak) _ =>
          let arr := if ak is AKnew_array then true else false in
          if replaced_new arr (bool_decide (Talign_val_t ∈ ts)) then BOdealloc AKnew false else op
      | _ => op
      end.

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
      | _ , _ => Agap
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
                KFthen (Fexec (genv_tu σ) ρ (cdtor_body body)) ::
                  ctor_frames cls p (cdtor_try (genv_tu σ) ρ body (KFcall Tvoid consts :: K)))
      | xty :: ts , pa :: args =>
          let qty := decompose_type xty.2 in
          if q_const qty.1 then
            Atau (Fconst (cQp.mut 1) (cQp.const 1) pa qty.2,
                  KFcbind ts args (Rbind xty.1 pa ρ) ((pa, qty.2) :: consts) cls p items body :: K)
          else Atau (Fcbind ts args (Rbind xty.1 pa ρ) consts cls p items body, K)
      | _ , _ => Agap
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
      | IIfield ty f None :: items =>
          match scalar_type ty with
          | Some _ => Atau (Finits tu ρ cls p items, K)
          | None =>
              (* The complete machine: an array of scalar objects without an
                 initializer. The elements stay uninitialized; the program
                 gets them ([Fclaim]). *)
              Adiff
                (match array_scalar ty with
                 | Some (ety, _, sz) =>
                     Atau (Fclaim ety sz (p ,, _field (Field cls f)) (Finits tu ρ cls p items), K)
                 | None => Agap
                 end)
          end
      | IIfield ty f (Some e) :: items =>
          Atau (Finitialize tu ρ ty (p ,, _field (Field cls f)) e,
                KFinits tu ρ cls p items :: K)
      | IInvbase b e :: items =>
          Atau (Fbase_ctor tu ρ b (p ,, _base cls b) e, KFinits tu ρ cls p items :: K)
      end.

    (** The initialization of the objects [items] in order ([wp_each]). *)
    Definition plan_each (tu : translation_unit) (ρ : region) (items : list (ptr * type * Expr))
        (free : FreeTemps.t) (K : list frame) : action :=
      match items with
      | nil => Atau (Fret (Rtemps free), K)
      | (p, ty, e) :: items =>
          Atau (Finitialize tu ρ ty p e, KFeach tu ρ items free :: parts_start tu false (p, ty) free K)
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
          | None =>
              (* The complete machine: a field of a class type with virtual
                 bases is a complete object. *)
              Adiff
                (if is_vstruct σ c then
                   Atau (Fvdestroy (genv_tu σ) c (p ,, o) true, KFthen (Fdmembers cls p flds) :: K)
                 else Agap)
          end
      | DIvsub o c :: flds =>
          Atau (Fvdestroy (genv_tu σ) c (p ,, o) false, KFthen (Fdmembers cls p flds) :: K)
      | DImut o c :: flds =>
          Atau (Fconst (cQp.const 1) (cQp.mut 1) (p ,, o) (Tnamed c),
                KFthen (Fdmembers cls p flds) :: K)
      | DIend :: _ => Atau (Fret Rdone, K)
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
    (** The start of a constructor with the body [ib] for the object at
        [thisp], for the complete machine: a class of [struct_ok_c], without
        delegation. *)
    Definition ctor_focus_c (c : Ctor) (ib : list Initializer * Stmt) (thisp : ptr)
        (args : list ptr) (va : option ptr) (st : Struct) : focus :=
      if struct_ok_c st then
        match ctor_items ib.1 st ,
              List.find (fun i => bool_decide (i.(init_path) = InitThis)) ib.1 with
        | Some items , None =>
            Fopen c.(c_class) thisp
              (Fcbind c.(c_params) args (Remp (Some thisp) va Tvoid) nil
                 c.(c_class) thisp items ib.2)
        | _ , _ => Fgap
        end
      else Fgap.

    (** The items of a constructor of a class with virtual bases
        ([wp_vstruct_initializer_list]): the non-virtual bases in order (a
        base with virtual bases gets the constructor on its non-virtual
        part, [IInvbase]), the identity, then the fields. *)
    Definition vctor_items (inits : list Initializer) (st : Struct) : option (list init_item) :=
      bs ← mapM (fun b => (if is_vstruct σ b.1 then IInvbase b.1 else IIbase b.1)
                            <$> base_init inits b.1) st.(s_bases);
      fs ← mapM (fun m => IIfield m.(mem_type) m.(mem_name) <$> member_init inits m)
             st.(s_fields);
      Some (bs ++ IIident :: fs).

    (** The start of a constructor of a class with virtual bases, for the
        object at [thisp] ([wp_ctor]): the constructor constructs the
        non-virtual part only. *)
    Definition vctor_focus (c : Ctor) (ib : list Initializer * Stmt) (thisp : ptr)
        (args : list ptr) (vs : VStruct) : focus :=
      if struct_ok_c vs.(vs_struct) then
        match vctor_items ib.1 vs.(vs_struct) ,
              List.find (fun i => bool_decide (i.(init_path) = InitThis)) ib.1 with
        | Some items , None =>
            Fopen c.(c_class) thisp
              (Fcbind c.(c_params) args (Remp (Some thisp) None Tvoid) nil
                 c.(c_class) thisp items ib.2)
        | _ , _ => Fgap
        end
      else Fgap.

    (** The start of a constructor of the union [u] with the body [ib] for
        the object at [thisp], for the complete machine
        ([wp_union_initializer_list]): the storage becomes the union. The
        active member is the member of the initializer; without an
        initializer, no member is active. *)
    Definition union_ctor_focus (c : Ctor) (ib : list Initializer * Stmt) (thisp : ptr)
        (args : list ptr) (va : option ptr) (u : decl.Union) : focus :=
      let start (oi : option nat) (items : list init_item) : focus :=
        Fopen_union c.(c_class) oi thisp
          (Fcbind c.(c_params) args (Remp (Some thisp) va Tvoid) nil
             c.(c_class) thisp items ib.2) in
      match ib.1 with
      | nil => start None nil
      | i :: nil =>
          match i.(init_path) with
          | InitField f =>
              match union_member u f with
              | Some (n, m) => start (Some n) [IIfield m.(mem_type) f (Some i.(init_init))]
              | None => Fgap
              end
          | _ => Fgap
          end
      | _ => Fgap
      end.

    (** The arguments of a variadic function: the parameters, then the
        location of the variable arguments ([bind_vars]). *)
    Definition va_split (args : list ptr) (f : list ptr -> ptr -> focus) : focus :=
      match rev args with
      | va :: args => f (rev args) va
      | nil => Fgap
      end.

    Definition enter_code (o : ObjValue) (args : list ptr) (K : list frame) : cfg :=
      match o with
      | Ofunction f =>
          match f.(f_body) , f.(f_arity) with
          | Some (Impl body) , Ar_Definite =>
              (Fbind f.(f_params) args (Remp None None f.(f_return)) nil body f.(f_return), K)
          | _ , _ =>
              (* The complete machine: the builtin functions of
                 [builtin_decode]. *)
              (Fdiff
                 (match f.(f_body) , f.(f_arity) with
                  | Some (Builtin b) , Ar_Definite =>
                      match builtin_decode b with
                      | Some op =>
                          let ts := (fun xt => drop_qualifiers xt.2) <$> f.(f_params) in
                          if runtime_forward op ts args is Some fo then fo else
                          let op := runtime_op op ts in
                          if bool_decide (length f.(f_params) = length args) then
                            Fbuiltin op f.(f_return) (combine (snd <$> f.(f_params)) args) nil
                          else Fgap
                      | None => Fgap
                      end
                  | Some (Impl body) , Ar_Variadic =>
                      va_split args (fun args va =>
                        Fbind f.(f_params) args (Remp None (Some va) f.(f_return)) nil body
                          f.(f_return))
                  | _ , _ => Fgap
                  end), K)
          end
      | Omethod m =>
          match m.(m_body) , m.(m_arity) , args with
          | Some (UserDefined body) , Ar_Definite , thisp :: args =>
              (Fbind m.(m_params) args (Remp (Some thisp) None m.(m_return)) nil body m.(m_return), K)
          | _ , _ , _ =>
              (* The complete machine: a compiler-provided body runs as a
                 user-defined body. *)
              (Fdiff
                 (match m.(m_body) , m.(m_arity) , args with
                  | Some (CompilerProvided body) , Ar_Definite , thisp :: args =>
                      Fbind m.(m_params) args (Remp (Some thisp) None m.(m_return)) nil body
                        m.(m_return)
                  | Some (UserDefined body) , Ar_Variadic , thisp :: args =>
                      va_split args (fun args va =>
                        Fbind m.(m_params) args (Remp (Some thisp) (Some va) m.(m_return)) nil body
                          m.(m_return))
                  (* A defaulted copy or move assignment operator of a union
                     ([wp_method]). *)
                  | Some Defaulted , Ar_Definite , [thisp; srcp] =>
                      match (genv_tu σ).(types) !! m.(m_class) with
                      | Some (Gunion _) => Fucopy_ref m.(m_class) srcp thisp true
                      | _ => Fgap
                      end
                  | _ , _ , _ => Fgap
                  end), K)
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
              | _ , _ , _ =>
                  (* The complete machine: a class of [struct_ok_c]. *)
                  (Fdiff (ctor_focus_c c ib thisp args None st), K)
              end
          | _ , _ , _ , _ =>
              (* The complete machine: a compiler-provided body runs as a
                 user-defined body. *)
              (Fdiff
                 (match c.(c_body) , c.(c_arity) , args , (genv_tu σ).(types) !! c.(c_class) with
                  | Some (CompilerProvided ib) , Ar_Definite , thisp :: args , Some (Gstruct st) =>
                      ctor_focus_c c ib thisp args None st
                  | Some (UserDefined ib) , Ar_Variadic , thisp :: args , Some (Gstruct st) =>
                      va_split args (fun args va => ctor_focus_c c ib thisp args (Some va) st)
                  (* A constructor of a union ([wp_ctor]). *)
                  | Some (UserDefined ib | CompilerProvided ib) , Ar_Definite , thisp :: args ,
                    Some (Gunion u) =>
                      union_ctor_focus c ib thisp args None u
                  | Some (UserDefined ib) , Ar_Variadic , thisp :: args , Some (Gunion u) =>
                      va_split args (fun args va => union_ctor_focus c ib thisp args (Some va) u)
                  (* A defaulted copy or move constructor of a union. *)
                  | Some Defaulted , Ar_Definite , [thisp; srcp] , Some (Gunion _) =>
                      Fucopy_ref c.(c_class) srcp thisp false
                  (* A constructor of a class with virtual bases. *)
                  | Some (UserDefined ib | CompilerProvided ib) , Ar_Definite , thisp :: args ,
                    Some (Gvstruct vs) =>
                      vctor_focus c ib thisp args vs
                  | _ , _ , _ , _ => Fgap
                  end), K)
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
                  (Fexec (genv_tu σ) (Remp (Some thisp) None Tvoid) (cdtor_body body),
                   KFdtor d.(d_class) thisp ::
                     cdtor_try (genv_tu σ) (Remp (Some thisp) None Tvoid) body K)
              | None =>
                  (* The complete machine: a class of [struct_ok_c]. *)
                  (Fdiff
                     (if struct_ok_c st then
                        Fexec (genv_tu σ) (Remp (Some thisp) None Tvoid)
                          (match b with
                           | UserDefined s | CompilerProvided s => cdtor_body s
                           | Defaulted => Sseq nil
                           end)
                      else Fgap),
                   if complete then
                     KFdtor d.(d_class) thisp ::
                       match b with
                       | UserDefined s | CompilerProvided s =>
                           cdtor_try (genv_tu σ) (Remp (Some thisp) None Tvoid) s K
                       | Defaulted => K
                       end
                   else K)
              end
          | _ , _ , _ =>
              (* The complete machine: the destructor of a union: the body,
                 then the end of the union object ([KFdtor_union]). *)
              (Fdiff
                 (match d.(d_body) , args , (genv_tu σ).(types) !! d.(d_class) with
                  | Some b , [thisp] , Some (Gunion _) =>
                      Fexec (genv_tu σ) (Remp (Some thisp) None Tvoid)
                        (match b with
                         | UserDefined s | CompilerProvided s => cdtor_body s
                         | Defaulted => Sseq nil
                         end)
                  (* The destructor of a class with virtual bases
                     ([wp_dtor]): the virtual bases are settled for the
                     class ([wp_enter_vbases]), the body, then the end of
                     the non-virtual part ([KFvdtor]). *)
                  | Some b , [thisp] , Some (Gvstruct vs) =>
                      if struct_ok_c vs.(vs_struct) then
                        Fvb_ident true d.(d_class) thisp
                          (Fexec (genv_tu σ) (Remp (Some thisp) None Tvoid)
                             (match b with
                              | UserDefined s | CompilerProvided s => no_fn_try s
                              | Defaulted => Sseq nil
                              end))
                      else Fgap
                  | _ , _ , _ => Fgap
                  end),
               match d.(d_body) , args , (genv_tu σ).(types) !! d.(d_class) with
               | Some b , [thisp] , Some (Gunion _) =>
                   if complete then
                     KFdtor_union d.(d_class) thisp ::
                       match b with
                       | UserDefined s | CompilerProvided s =>
                           cdtor_try (genv_tu σ) (Remp (Some thisp) None Tvoid) s K
                       | Defaulted => K
                       end
                   else K
               | Some _ , [thisp] , Some (Gvstruct _) =>
                   if complete then KFvdtor d.(d_class) thisp :: K else K
               | _ , _ , _ => K
               end)
          end
      | _ => (Fgap, K)
      end.

    (** The call of the code at [fp] through a pointer of type [ft]. The call
        has no step if there is no code at [fp], or if the code has a
        different type. *)
    Definition plan_call (ft : type) (fp : ptr) (args : list ptr) (K : list frame) : action :=
      Apure (fun c' => exists o,
        mem_code σ fp o /\ ft = type_of_value o /\
        c' = enter_code o args (noexcept_frames o K)).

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
            (* the incomplete machine does not model the dispatch through
               virtual bases ([vdispatch]): it loops. The complete machine
               calls the final overrider ([Fvimpl]). *)
            match dispatch.vdispatch σ cls path fn with
            | Some r => c' = (Fdiff (Fvimpl tq fty this args r), K)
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

    (** The parts of an object of the class [cls] whose constness changes
        with the object: the bases, and the fields that are not
        <<mutable>> (<https://eel.is/c++draft/dcl.stc#9>). *)
    Definition const_parts (cls : globname) (st : Struct) (p : ptr) : list (ptr * decltype) :=
      ((fun b => (p ,, _base cls b.1, Tnamed b.1)) <$> st.(s_bases)) ++
      omap (fun m => if m.(mem_mutable) then None
                     else Some (p ,, _field (Field cls m.(mem_name)), m.(mem_type)))
        st.(s_fields).

    Definition plan_const (from to : cQp.t) (p : ptr) (ty : decltype)
        (K : list frame) : action :=
      let '(cv, rty) := decompose_type ty in
      if q_const cv then Atau (Fret Rdone, K)
      else if bool_decide (cQp.frac from = 1%Qp /\ cQp.frac to = 1%Qp) then
        match const_scalar rty with
        | Some ety =>
            Aretag ety (cQp.is_const from) (cQp.is_const to) p (Fret Rdone, K)
        | None =>
            (* The complete machine: the change for each part of a class
               object ([const_parts]) and for each element of an array. *)
            Adiff
              (match rty with
               | Tnamed cls =>
                   match (genv_tu σ).(types) !! cls with
                   | Some (Gstruct st) => Atau (Fconst_each from to (const_parts cls st p), K)
                   (* A union: the change for its active member, if the
                      member is not <<mutable>>. *)
                   | Some (Gunion u) =>
                       Amem (fun m c' => exists oi,
                         mem_union_active σ m cls p oi /\
                         c' = (match oi with
                               | Some i =>
                                   match u.(u_fields) !! i with
                                   | Some mb =>
                                       if mb.(mem_mutable) then Fret Rdone
                                       else Fconst from to (p ,, _field (Field cls mb.(mem_name)))
                                              mb.(mem_type)
                                   | None => Fgap
                                   end
                               | None => Fret Rdone
                               end, K))
                   | _ => Agap
                   end
               | Tarray ety n =>
                   Atau (Fconst_each from to
                           ((fun i => (p .[ erase_qualifiers ety ! Z.of_N i ], ety)) <$> seqN 0 n), K)
               (* A reference: the machine stores it as a mutable object
                  ([ref_type]), and no expression changes it. *)
               | Tref _ | Trv_ref _ => Atau (Fret Rdone, K)
               | _ => Agap
               end)
        end
      else Agap.

    (** *** Exceptions: handlers and unwinding *)

    (** Each step of [path] from the class [cls] goes to a public base
        class. *)
    Fixpoint path_public (cls : globname) (path : list globname) : bool :=
      match path with
      | nil => true
      | b :: path =>
          match (genv_tu σ).(types) !! cls with
          | Some (Gstruct st) => bool_decide (b ∉ st.(s_nonpublic_bases))
          | _ => false
          end && path_public b path
      end.

    Definition path_ptr (p : ptr) (cls : globname) (path : list globname) : ptr :=
      (foldl (fun (pc : ptr * globname) b => (pc.1 ,, _base pc.2 b, b)) (p, cls) path).1.

    (** The match of a handler with an exception object of type [ety] at [p]
        ([except.handle]/3). [CMyes q e]: the handler matches, [q] is the
        object that [Eopaque_ref 0] names (the exception object or its base
        subobject), and [e] initializes the parameter if the AST gives no
        initializer. [CMgap]: the machine does not know the answer. A
        handler for a base class matches only if the base is public and not
        ambiguous. *)
    Variant catch_match : Type :=
    | CMno
    | CMgap
    | CMyes (q : ptr) (e : Expr).

    (** The type [t] has the type of a function in it, also in the arguments of
        a template. The types of functions do not have <<noexcept>> in the AST
        (SkyLabsAI/BRiCk#633), so two such types can be equal here and
        different in the program. The machine does not match them. *)
    Fixpoint has_fn_type (t : type) : bool :=
      match t with
      | Tfunction _ => true
      | Tptr t | Tref t | Trv_ref t | Tarray t _ | Tincomplete_array t | Tqualified _ t
      | Trealigned _ t => has_fn_type t
      | Tmember_pointer c t => has_fn_type c || has_fn_type t
      | Tnamed n | Tenum n => name_has_fn_type n
      | _ => false
      end
    with name_has_fn_type (n : name) : bool :=
      match n with
      | Ninst n args => name_has_fn_type n || existsb arg_has_fn_type args
      | Nscoped n _ => name_has_fn_type n
      | _ => false
      end
    with arg_has_fn_type (a : temp_arg) : bool :=
      match a with
      | Atype t => has_fn_type t
      | Apack args => existsb arg_has_fn_type args
      | _ => false
      end.

    (** The qualification conversion of a pointer to the type [t1] with the
        qualifiers [q1] to a pointer to [t2] ([conv.qual]/3). [outer]: each
        level between the pointer and this one is <<const>> in the result. Since
        C++20, an array with a bound converts to an array without one. *)
    Fixpoint qual_conv (outer : bool) (q1 : type_qualifiers) (t1 t2 : type) {struct t1} : bool :=
      match t1 with
      | Tqualified q t1 => qual_conv outer (merge_tq q1 q) t1 t2
      | _ =>
          let '(q2, c2) := decompose_type t2 in
          (* Rocq copies the default case of the match below about 4000 times,
             and would search the [Decision] instance for each copy. *)
          let same := bool_decide (t1 = c2) in
          is_tq_le q1 q2 && (bool_decide (q1 = q2) || outer) &&
          match t1 , c2 with
          | Tptr t1 , Tptr t2 => qual_conv (outer && q_const q2) QM t1 t2
          | Tmember_pointer cls1 t1 , Tmember_pointer cls2 t2 =>
              bool_decide (cls1 = cls2) && qual_conv (outer && q_const q2) QM t1 t2
          | Tarray t1 n1 , Tarray t2 n2 => bool_decide (n1 = n2) && qual_conv outer QM t1 t2
          | Tarray t1 _ , Tincomplete_array t2 =>
              (2020 <=? lang_version.to_N (language_version (genv_tu σ)))%N && outer && qual_conv outer QM t1 t2
          | Tincomplete_array t1 , Tincomplete_array t2 => qual_conv outer QM t1 t2
          | _ , _ => same
          end
      end.

    (** The type [t] without the bounds of its arrays. Two similar pointer
        types ([conv.qual]/2) are equal without the qualifiers and the bounds;
        [qual_conv] compares the bounds. *)
    Fixpoint forget_bounds (t : type) : type :=
      match t with
      | Tptr t => Tptr (forget_bounds t)
      | Tarray t _ | Tincomplete_array t => Tincomplete_array (forget_bounds t)
      | Tmember_pointer cls t => Tmember_pointer cls (forget_bounds t)
      | _ => t
      end.

    (** The type [t] without the alignments of typedefs ([Trealigned]), and
        without the qualifiers of the class of a pointer to member. In C++,
        such a typedef names the same type: after <<typedef const S CS;>>, the
        types <<int CS::*>> and <<int S::*>> are the same ([class.name]/5). *)
    Fixpoint forget_align (t : type) : type :=
      match t with
      | Trealigned _ t => forget_align t
      | Tqualified q t => Tqualified q (forget_align t)
      | Tptr t => Tptr (forget_align t)
      | Tref t => Tref (forget_align t)
      | Trv_ref t => Trv_ref (forget_align t)
      | Tarray t n => Tarray (forget_align t) n
      | Tincomplete_array t => Tincomplete_array (forget_align t)
      | Tmember_pointer cls t => Tmember_pointer (drop_qualifiers (forget_align cls)) (forget_align t)
      | _ => t
      end.

    (** The type [t] has an attribute that the AST keeps. Some of them do not
        change the type (<<may_alias>>), others do, and the AST does not tell. *)
    Fixpoint has_type_attr (t : type) : bool :=
      match t with
      | Tattributed _ _ => true
      | Tptr t | Tref t | Trv_ref t | Tarray t _ | Tincomplete_array t | Tqualified _ t
      | Trealigned _ t => has_type_attr t
      | Tmember_pointer cls t => has_type_attr cls || has_type_attr t
      | _ => false
      end.

    (** The type [t] without qualifiers, attributes and alignments at its
        head. *)
    Fixpoint type_head (t : type) : type :=
      match t with
      | Tqualified _ t | Trealigned _ t | Tattributed _ t => type_head t
      | _ => t
      end.

    Definition is_arith_head (t : type) : bool :=
      match type_head t with
      | Tnum _ _ | Tchar_ _ | Tbool | Tfloat_ _ | Tenum _ => true
      | _ => false
      end.

    (** One of the types is a pointer and the other is a class or an arithmetic
        type. Then a handler for one does not match the other, with each
        attribute. *)
    Definition ptr_mismatch (t1 t2 : type) : bool :=
      let ptr t := match type_head t with
                   | Tptr _ | Tnullptr | Tmember_pointer _ _ => true
                   | _ => false
                   end in
      let obj t := is_arith_head t || (if type_head t is Tnamed _ then true else false) in
      (ptr t1 && obj t2) || (obj t1 && ptr t2).

    (** The qualifiers of [t]. An array has those of its elements
        ([basic.type.qualifier]/3). *)
    Fixpoint type_cv (t : type) : type_qualifiers :=
      match t with
      | Tqualified q t => merge_tq q (type_cv t)
      | Tarray t _ | Tincomplete_array t => type_cv t
      | _ => QM
      end.

    Definition catch_type (t : type) (ety : type) (p : ptr) : catch_match :=
      let '(isref, u) := match drop_qualifiers t with
                         | Tref u => (true, u)
                         | _ => (false, t)
                         end in
      let '(cvu, u0) := decompose_type u in
      let ety := drop_qualifiers ety in
      let obj (t : type) (q : ptr) : catch_match :=
        CMyes q (if isref then Eopaque_ref 0 (Tref u) else Ecast Cl2r (Eopaque_ref 0 (Tref t))) in
      if has_fn_type ety && has_fn_type u0 then CMgap else
      if bool_decide (u0 = ety) then obj ety p else
      if ptr_mismatch ety u0 then CMno else
      if has_type_attr ety || has_type_attr u0 then CMgap else
      (* The same type in C++, but not in the AST: the machine has no access to
         the exception object at the type of the handler. *)
      let same := bool_decide (normalize_type (forget_align u0) = normalize_type (forget_align ety)) in
      if same && (isref || negb (is_pointer ety)) then CMgap else
      let is_mptr t := if t is Tmember_pointer _ _ then true else false in
      if bool_decide (forget_align u0 <> u0) && negb (is_pointer u0 || is_mptr u0 || is_arith_head u0)
      then CMgap else
      if (if ety is Trealigned _ _ then true else false) && negb (is_arith_head ety) then CMgap else
      match ety , u0 with
      | Tnamed cls , Tnamed base =>
          if name_has_fn_type base then CMgap else
          match base_paths 64 cls base with
          | Some [path] =>
              if path_public cls path then obj (Tnamed base) (path_ptr p cls path) else CMno
          | Some _ => CMno
          | None => CMgap
          end
      | Tptr t1 , Tptr t2 =>
          (* The qualifiers of an array are those of its elements. *)
          let t1 := normalize_type (forget_align t1) in
          let t2 := normalize_type (forget_align t2) in
          let c1 := (decompose_type t1).2 in
          let '(q2, c2) := decompose_type t2 in
          if isref && negb (q_const cvu) then CMno else
          let conv (e : Expr) : catch_match :=
            if negb (is_tq_le (type_cv t1) q2) then CMno
            else if isref then CMgap
            else CMyes p e in
          let v := Ecast Cl2r (Eopaque_ref 0 (Tref ety)) in
          if bool_decide (forget_bounds (erase_qualifiers c1) = forget_bounds (erase_qualifiers c2)) then
            if qual_conv true QM t1 t2 then
              if isref then CMgap
              else CMyes p (Ecast (if bool_decide (erase_qualifiers ety = erase_qualifiers u0)
                                   then Cnoop u0 else Cbitcast u0) v)
            else CMno
          else
          match c1 , c2 with
          | Tfunction _ , Tvoid => CMno
          | _ , Tvoid => conv (Ecast (Cbitcast u0) v)
          | Tnamed cls , Tnamed base =>
              if name_has_fn_type base then CMgap else
              match base_paths 64 cls base with
              | Some [path] =>
                  if path_public cls path
                  then conv (Ecast (Cderived2base (Tnamed <$> removelast path) u0) v)
                  else CMno
              | Some _ => CMno
              | None => CMgap
              end
          | _ , _ => CMno
          end
      | Tnullptr , Tptr _ =>
          if isref then (if q_const cvu then CMgap else CMno)
          else CMyes p (Ecast (Cnull2ptr u0) (Ecast Cl2r (Eopaque_ref 0 (Tref ety))))
      | Tnullptr , Tmember_pointer _ _ =>
          if isref then (if q_const cvu then CMgap else CMno)
          else CMyes p (Ecast (Cnull2memberptr u0) (Ecast Cl2r (Eopaque_ref 0 (Tref ety))))
      (* A qualification conversion. The conversion to a pointer to member of
         a derived class is not for handlers ([except.handle]/3). *)
      | Tmember_pointer c1 t1 , Tmember_pointer c2 t2 =>
          let cls c := drop_qualifiers (forget_align c) in
          let t1 := normalize_type (forget_align t1) in
          let t2 := normalize_type (forget_align t2) in
          if bool_decide (cls c1 = cls c2) &&
             bool_decide (forget_bounds (erase_qualifiers t1) = forget_bounds (erase_qualifiers t2)) &&
             qual_conv true QM t1 t2
          then
            if isref then (if q_const cvu then CMgap else CMno)
            (* One class with two types in the AST: [static_ok] refuses the cast. *)
            else if bool_decide (c1 <> c2) then CMgap
            else CMyes p (Ecast (Cnoop u0) (Ecast Cl2r (Eopaque_ref 0 (Tref ety))))
          else CMno
      | Tfunction _ , _ => CMgap
      | _ , _ => CMno
      end.

    (** The first handler of [hs] that matches the exception object of type
        [ety] at [p] ([except.handle]/4), and its activation: the
        parameter, then the body. Without such a handler, the unwinding goes
        on. *)
    Fixpoint plan_handlers (tu : translation_unit) (ρ : region) (rethrow : bool)
        (hs : list (Handler_ type Expr Stmt)) (tu0 : translation_unit) (ety : type) (p : ptr)
        (K : list frame) : action :=
      match hs with
      | nil => Atau (Funwind tu0 ety p false FreeTemps.id, K)
      | Hcatch_all s :: _ => Atau (Fexec tu ρ s, KFhandler tu0 ety p rethrow :: K)
      | Hcatch x t init s :: hs =>
          match catch_type t ety p with
          | CMno => plan_handlers tu ρ rethrow hs tu0 ety p K
          | CMgap => Agap
          | CMyes q e =>
              Atau (Fdecl tu (Rbind (localname.opaque 0) q ρ)
                      (Dvar (default (localname.opaque 1) x) t (Some (default e init))),
                    KFcatch tu s :: KFhandler tu0 ety p rethrow :: K)
          end
      end.

    (** The search for a handler ([except.handle]/8, [except.terminate]/1): an
        exception of type [ty] in the frames [K] calls <<std::terminate>>. It
        leaves the program, a <<noexcept>> function, a destructor in the
        unwinding, or the initialization of a handler parameter. Then the
        machine stops and does not unwind; an implementation can unwind up to
        there ([except.terminate]/2). [init]: the frames above [K] finished an
        initialization and destroy its temporaries. If it is that of a handler
        parameter, the handler is active and the exception goes on
        ([except.handle]/9, as in [handled_exn]). The result is also [true] at
        a frame whose unwinding the machine does not model ([KFno_unwind]), and
        if the machine does not know if a handler matches ([CMgap]) and no
        later one matches: it stops for all of them. *)
    Fixpoint unwind_ends (ty : type) (p : ptr) (init : bool) (K : list frame) : bool :=
      match K with
      | nil | (KFnoexcept | KFunwind _ _ _ _ _ | KFno_unwind) :: _ => true
      | KFcatch _ _ :: K => if init then unwind_ends ty p false K else true
      | KFtry _ _ _ hs :: K =>
          if existsb (fun h => match h with
                               | Hcatch_all _ => true
                               | Hcatch _ t _ _ =>
                                   if catch_type t ty p is CMyes _ _ then true else false
                               end) hs
          then false else unwind_ends ty p false K
      | KFret (Rtemps _ | Renv _ _) :: K => unwind_ends ty p true K
      | (KFinit_clean _ | KFinit_const _ _ | KFinit_addfree _ | KFdecl _ _ _
         | KFdecl_ext _ _ _ _) :: K =>
          unwind_ends ty p init K
      | _ :: K => unwind_ends ty p false K
      end.

    (** The destruction of the constructed subobjects of the object of class
        [cls] at [q], whose constructor did not finish: [r] is the number of
        the items of [ctor_items] that did not start. [done]: also the
        current item is complete. The result is a list for [Fdmembers]. *)
    Definition ctor_undo (cls : globname) (r : nat) (done : bool) : option (list dtor_item) :=
      match (genv_tu σ).(types) !! cls with
      | Some (Gstruct st) =>
          let nb := length st.(s_bases) in
          let tot := (nb + 1 + length st.(s_fields))%nat in
          let c := if done then (tot - r)%nat else (tot - r - 1)%nat in
          let bases := mjoin ((fun b => [DIsettle b.1; DIsub (o_base σ cls b.1) (FKclass b.1)]) <$>
                                rev (firstn c st.(s_bases))) in
          Some ((if bool_decide (c <= nb)%nat then bases else
                 flat_map (fun m => dtor_subs σ (o_field σ (Field cls m.(mem_name))) m.(mem_type))
                   (rev (firstn (c - nb - 1) st.(s_fields))) ++ DIrevert :: bases) ++ [DIend])
      (* A union: the member did not finish. If it is complete, the machine
         does not know if its destructor runs. *)
      | Some (Gunion _) => if done then None else Some [DIend]
      | _ => None
      end.

    (** The destruction of the item before the [r] last items of
        [ctor_items] (the first item of [ctor_undo cls r true]). *)
    Definition ctor_undo_last (cls : globname) (r : nat) : option (list dtor_item) :=
      match (genv_tu σ).(types) !! cls with
      | Some (Gstruct st) =>
          let nb := length st.(s_bases) in
          let i := (nb + 1 + length st.(s_fields) - r - 1)%nat in
          Some ((if bool_decide (i < nb)%nat then
                  match st.(s_bases) !! i with
                  | Some b => [DIsettle b.1; DIsub (o_base σ cls b.1) (FKclass b.1)]
                  | None => nil
                  end
                else
                  match st.(s_fields) !! (i - nb - 1)%nat with
                  | Some m =>
                      if bool_decide (i = nb) then nil
                      else dtor_subs σ (o_field σ (Field cls m.(mem_name))) m.(mem_type)
                  | None => nil
                  end) ++ [DIend])
      | _ => None
      end.

    (** The destruction of the subobjects [ps] in order, without the end of
        their storage. *)
    Definition plan_parts (tu : translation_unit) (ps : list init_part) (K : list frame) :
        action :=
      match ps with
      | nil => Atau (Fret Rdone, K)
      | PTfree f :: ps => Atau (Ffree tu f, KFthen (Fparts tu ps) :: K)
      | PTobj q t :: ps =>
          match decompose_type t with
          | (cv, Tnamed c) =>
              (* A <<const>> object becomes mutable, as in [plan_destroy]. *)
              if q_const cv then
                Atau (Fconst (cQp.const 1) (cQp.mut 1) q (Tnamed c),
                      KFthen (Fparts tu (PTobj q (Tnamed c) :: ps)) :: K)
              else
              match class_dtor (genv_tu σ) c with
              | Some dn => Atau (Fcall (dtor_type c) (_global dn) [q], KFpart tu ps :: K)
              | None =>
                  if is_vstruct σ c then
                    Atau (Fvdestroy (genv_tu σ) c q true, KFthen (Fparts tu ps) :: K)
                  else Agap
              end
          | (_, Tarray ety n) =>
              Atau (Fparts tu (((fun i => PTobj (q .[ erase_qualifiers ety ! Z.of_N i ]) ety) <$>
                                  rev (seqN 0 n)) ++ ps), K)
          | _ => Atau (Fparts tu ps, K)
          end
      end.

    (** The deallocation of the storage of a new-expression whose
        initialization exits by an exception ([expr.new]/27): the end of the
        storage for a function of the C++ runtime, if the program replaces no
        global function ([replaced_any]); else the end of the record of the new
        object ([Fend_new]) and a call of the function. *)
    Definition plan_new_undo (tu : translation_unit)
        (cleanup : option (new_cleanup.t name type)) (nargs : nat)
        (storage : option (alloc_kind * ptr * N * (type * ptr))) (K : list frame) : action :=
      match storage , cleanup with
      | None , _ | _ , None => Atau (Fret Rdone, K)
      | Some (ak, ps, sz, (ty, pobj)) , Some c =>
          let fn := c.(new_cleanup.fn) in
          match (genv_tu σ).(symbols) !! fn.1 with
          | Some (Ofunction f) =>
              let has_body := if f.(f_body) is Some (Impl _) then true else false in
              if bool_decide (nargs <> O) then Agap else
              if has_body || replaced_any then
                  if c.(new_cleanup.pass_align) then Agap else
                  let x := localname.opaque 0 in
                  let pty := Tptr Tvoid in
                  let args := Ecast Cl2r (Evar x pty) ::
                    (if c.(new_cleanup.pass_size)
                     then [Eint (Z.of_N sz) (abi.size_t_type tu.(abi))] else nil) in
                  Aalloc pty (fun q =>
                    (Fend_new ENdelete ty pobj (Fret (Rval (Vptr ps) FreeTemps.id)),
                     KFinit_store pty false q ::
                       KFdecl tu (Rbind x q (Remp None None Tvoid)) (FreeTemps.delete (Some x) pty q) ::
                       KFcatch tu (Sexpr (Ecall (Ecast Cfun2ptr (Eglobal fn.1 fn.2)) args)) :: K))
              else Atau (Ffree_storage ak ps Rdone, K)
          | _ => Agap
          end
      end.

    Definition res_temps (r : res) : FreeTemps.t :=
      match r with
      | Rval _ f | Rloc _ f | Rtemps f | Renv _ f | Rbf _ _ f => f
      | _ => FreeTemps.id
      end.

    (** The result type of the function whose body runs in [K]. *)
    Fixpoint fun_ret (K : list frame) : option type :=
      match K with
      | nil => None
      | KFcall ret _ :: _ => Some ret
      | _ :: K => fun_ret K
      end.

    (** The parameter of a handler is complete: the handler is active, so an
        exception leaves the handler ([handled_exn]). *)
    Definition active_handler (K : list frame) : list frame :=
      match K with
      | KFcatch _ _ :: K => K
      | _ => K
      end.

    (** The destructor of a temporary or of a local variable throws, but
        another object is complete that was constructed later: the object that
        a <<return>> statement initializes, a variable whose initializer has
        the temporary, or a subobject. That object is destroyed first
        ([except.ctor]/2: the reverse order of the construction). The frames
        [gs] destroy the older objects, and [K] starts at the frame that keeps
        the result of the initialization ([KFret]) or the next one. [f] are
        temporaries that are older than the object. [None]: no such object. *)
    Fixpoint complete_obj (tu : translation_unit) (ty : type) (p : ptr) (gs : list frame)
        (f : FreeTemps.t) (K : list frame) : option action :=
      let gs' := (gs ++ [KFaddfree f])%list in
      let undo c K' : option action :=
        Some (Atau (c, KFunwind tu ty p false FreeTemps.id :: gs' ++ K')) in
      match K with
      | ((KFtemp _ _ | KFargcls _ _ | KFthrow _ _ _ | KFdecl _ _ _ | KFreturn _ _
        | KFstatic _ _ | KFext _ _ _) as fr) :: K =>
          Some (Atau (Funwind tu ty p true FreeTemps.id, fr :: gs' ++ active_handler K))
      (* The variable is destroyed, then the lifetime-extended temporaries
         without a mark in the frames [gs']: they are younger than the
         temporaries there. The others are destroyed at their marks. Or all
         lifetime-extended temporaries are destroyed first (GCC). *)
      | (KFdecl_ext tu' ρ f' ext as fr) :: K =>
          let u := Funwind tu ty p true FreeTemps.id in
          let c := (u, fr :: gs' ++ active_handler K) in
          Some match frames_marks gs' with
               | nil => Atau c
               | qs =>
                   Achoice (u, KFdecl_ext tu' ρ f' (ext_filter false qs ext) :: gs' ++
                                 KFdecl_ext tu' ρ FreeTemps.id (ext_filter true qs ext) ::
                                 active_handler K) c
               end
      | KFparts tu' arr ps (Some c) :: K =>
          undo (Fparts tu' [PTobj c.1 c.2]) (KFparts tu' arr ps None :: K)
      | (KFinits _ _ cls q its :: _) as K =>
          match ctor_undo_last cls (length its) with
          | Some its => undo (Fdmembers cls q its) K
          | None => Some Agap
          end
      | (KFinit_clean _ | KFinit_const _ _ | KFeach _ _ _ _
        | KFinitlist _ _ _ _ _ _ _ | KFarrloop _ _ _ _ _ _ _ _) :: K =>
          complete_obj tu ty p gs f K
      | KFinit_addfree f' :: K => complete_obj tu ty p gs (f >*> f') K
      | _ => None
      end.

    Definition plan_complete_obj (tu : translation_unit) (ty : type) (p : ptr) (gs K : list frame) :
        option action :=
      match K with
      | KFret (Rtemps f) :: K => complete_obj tu ty p gs f K
      | KFret (Renv _ f) :: K => Some (Atau (Funwind tu ty p false f, gs ++ active_handler K))
      | KFret (Rstmt (ReturnVal q)) :: K =>
          (* The frame [KFreturn] is for the storage. *)
          Some match fun_ret K with
               | Some ret =>
                   Atau (Fparts tu [PTobj q ret],
                         KFunwind tu ty p false FreeTemps.id :: gs ++ KFreturn tu q :: K)
               | None => Agap
               end
      | KFthen (Finits tu' ρ cls q its) :: K =>
          complete_obj tu ty p gs FreeTemps.id (KFinits tu' ρ cls q its :: K)
      (* The copy of an array: the element that is complete ([parts_done]). *)
      | KFthen (Farrloop _ _ _ _ _ _ _ _) :: KFparts tu' arr (PTobj q t :: ps) None :: K =>
          complete_obj tu ty p gs FreeTemps.id (KFparts tu' arr ps (Some (q, t)) :: K)
      | _ => None
      end.

    (** The frames that destroy the remaining temporaries or variables of one
        list ([plan_free]), and the other frames. *)
    Fixpoint free_frames (K : list frame) : list frame * list frame :=
      match K with
      | (KFthen (Ffree _ _) as fr) :: K => let r := free_frames K in (fr :: r.1, r.2)
      | _ => (nil, K)
      end.

    (** One step of the unwinding ([except.ctor]): the exception object of
        type [ty] at [p] leaves the frame [fr], which is over [K]. The frame
        tells which objects are constructed: the temporaries of the finished
        operands, the variables of a scope, the subobjects of an object in
        construction. The machine destroys them, the last one first, then
        goes on with [K]. An object whose own initialization did not finish
        is not destroyed; its storage ends ([Aabandon]). The machine stops at
        a frame that has no case here.

        The unwinding does not start for an exception that calls
        <<std::terminate>> ([unwind_ends]). *)
    Definition plan_unwind (tu : translation_unit) (ty : type) (p : ptr) (done : bool)
        (fr : frame) (K : list frame) : action :=
      let next_in tu f : action := Atau (Funwind tu ty p false f, K) in
      let next f : action := next_in tu f in
      let pass : action := Atau (Funwind tu ty p done FreeTemps.id, K) in
      let run_in tu c f : action := Atau (c, KFunwind tu ty p false f :: K) in
      let run c : action := run_in tu c FreeTemps.id in
      let abandon q f : action := Aabandon q (Funwind tu ty p false f, K) in
      let abandon_var tu f g : action :=
        match f with
        | FreeTemps.delete _ _ q => Aabandon q (Funwind tu ty p false g, K)
        (* The variable is destroyed already ([complete_obj]). *)
        | FreeTemps.id => next_in tu g
        | _ => Agap
        end in
      let undo cls q r done : action :=
        match ctor_undo cls r done with
        | Some its => run (Fdmembers cls q its)
        | None => Agap
        end in
      match fr with
      (* frames without objects *)
      | KFl2r _ | KFbf_field _ _ | KFbf_glvalue | KFbf_comma _ _ _ | KFbf_cond _ _ _ _ _
      | KFbf_l2r _ | KFunop _ _ _ _ | KF2fst _ _ _ | KFseqand _ _ _ _ _ | KFseqor _ _ _ _ _
      | KFcomma _ _ _ _ | KFdiscard | KFbf_discard | KFaddrof | KFderef _
      | KFcond _ _ _ _ _ _ | KFclean _ | KFint2bool _ | KFptr2bool | KFintegral _ _ _
      | KFfloat _ _ _ | KFany_nan _ | KFconst _ | KFoffset _ | KFoffset_loc _ _ | KFdyncast _ _
      | KFdyncast_loc _ _ | KFtypeid _ _ | KFinit_store _ _ _ | KFinit_ref _ _
      | KFincdec _ _ _ _ _ _ | KFarith _ _ _ _ _ _ _ _ | KFincdec_ptr _ _ _ _
      | KFbinop1 _ _ _ _ _ _ | KFmember _ _ _ | KFignore _ _ _ _ _ | KFinit_comma _ _ _ _ _
      | KFcond2 _ _ _ _ _ _ _ | KFinit_cond2 _ _ _ _ _ _ _ _
      | KFinit_cond _ _ _ _ _ _ _ | KFexpr _ | KFif _ _ _ _ _ | KFseq _ _ _ | KFdecl_block _ _
      | KFloop _ _ _ | KFdo _ _ _ | KFfor _ _ _ | KFfor_decl _ _ _ _ | KFswitch _ _ _ _
      | KFswitch_sel _ _ _ _ _ | KFswitch_body | KFlabels _ _ _ _
      | KFva_start _ | KFva_arg _ _ | KFstmt_expr
      | KFcallee _ _ | KFmutables _ | KFfunptr | KFthis _ | KFnew _ _ _ _ | KFdelete _ _ _ _ | KFdelete_arr _ _ _ _
      | KFnew_bound _ _ _ _ _ _ _ _ | KFbindings _ _ _ | KFptr2int _ _ | KFvbcast _ _ _ _
      | KFarrloop_src _ _ _ _ _ _ _ _ | KFcast_ref => next FreeTemps.id
      (* The current initialization stays complete. *)
      | KFinit_clean _ | KFinit_const _ _ => pass
      | KFinit_addfree f => Atau (Funwind tu ty p done f, K)
      (* temporaries of the finished operands *)
      | KF2snd _ r _ | KFbf_store _ _ r | KFstore _ _ r | KFfree_ret _ _ r | KFthen_ret r =>
          next (res_temps r)
      | KFtobool _ f | KFaddfree f | KFcond2_br _ _ _ _ _ _ f
      | KFinit_cond2_br _ _ _ _ _ _ _ f | KFrecv _ _ f
      | KFbvar _ _ _ _ _ f | KFbbind _ _ _ _ _ f | KFnew_arr _ _ _ _ _ _ f => next f
      | KFatom_arg _ _ _ _ _ acc _ => next (foldr (fun a f => a.2 >*> f) FreeTemps.id acc)
      | KFargs _ _ _ _ acc _ _ => next (foldr (fun a f => a.2 >*> f) FreeTemps.id acc)
      (* [f] has the destructors of the parameters: they can use the
         parameters in [ifree], which have no destructor. *)
      | KFcall_ret tu _ _ ifree f | KFinit_ret tu _ ifree f => next_in tu (f >*> ifree)
      | KFscope tu f | KFdecls tu _ f => next_in tu f
      (* After a destruction or before the next step. *)
      | KFret r =>
          match r with
          | Rtemps f =>
              default (Atau (Funwind tu ty p true f, K)) (plan_complete_obj tu ty p nil (fr :: K))
          (* The result object of the function ([except.ctor]/2). *)
          | Rstmt (ReturnVal _) => default Agap (plan_complete_obj tu ty p nil (fr :: K))
          | Renv _ _ =>
              default (next (res_temps r)) (plan_complete_obj tu ty p nil (fr :: K))
          | Rstmt (ReturnNRVO _ _) => Agap
          | Robj _ => Agap
          | _ => next (res_temps r)
          end
      | KFthen f =>
          match f with
          | Ffree tu' g =>
              let r := free_frames (fr :: K) in
              default (next_in tu' g) (plan_complete_obj tu ty p r.1 r.2)
          | Ffree_storage ak q r => run_in tu (Ffree_storage ak q Rdone) (res_temps r)
          (* A delete-expression calls the deallocation function also if the
             destructor threw ([expr.delete]/7). *)
          | Fdealloc op t sz q r => run_in tu (Fdealloc op t sz q Rdone) (res_temps r)
          | Fdmembers _ _ _ | Fparts _ _ | Ffree_obj _ _ => run f
          | Finits _ _ _ _ _ => default Agap (plan_complete_obj tu ty p nil (fr :: K))
          (* The body of a constructor whose initializers threw: the frame
             [KFinits] destroyed the subobjects. *)
          | Fexec _ _ _ =>
              match K with
              | KFctor _ _ :: K => Atau (Funwind tu ty p false FreeTemps.id, K)
              | _ => next FreeTemps.id
              end
          | Fret r => next (res_temps r)
          | Farrloop _ _ _ _ _ _ _ _ => next FreeTemps.id
          | _ => Agap
          end
      (* objects in initialization *)
      | KFargobj q => abandon q FreeTemps.id
      | KFtemp t q | KFargcls t q | KFext t q _ =>
          if done then next (FreeTemps.delete None t q) else abandon q FreeTemps.id
      | KFthrow tu t q =>
          if done then next_in tu (FreeTemps.delete None t q)
          else Aabandon q (Funwind tu ty p false FreeTemps.id, K)
      | KFdecl tu _ f => if done then next_in tu f else abandon_var tu f FreeTemps.id
      | KFdecl_ext tu _ f ext =>
          if done then next_in tu (ext_free f ext) else abandon_var tu f ext
      | KFreturn _ q =>
          (* The storage of the result object is that of the caller. A handler
             of this function can initialize it again. *)
          if bool_decide (ret_slot K = Some q) then
            match fun_ret K with
            | Some ret =>
                if done then
                  Atau (Fparts tu [PTobj q ret],
                        KFunwind tu ty p false FreeTemps.id :: KFreturn tu q :: K)
                else Akeep_obj ret q (Funwind tu ty p false FreeTemps.id, K)
            | None => Agap
            end
          else abandon q FreeTemps.id
      (* The next evaluation of the declaration initializes the variable
         again ([stmt.dcl]/3), but not if the variable is complete and a
         destructor of a temporary threw. *)
      | KFstatic nm _ =>
          if done then run (Fstatic_set nm SSdone (Fret Rdone)) else
          let undo := run (Fstatic_set nm SSnone (Fret Rdone)) in
          match (genv_tu σ).(symbols) !! nm with
          | Some (Ovar t _) =>
              match scalar_type t , decompose_type t with
              | Some _ , _ | None , (_, (Tref _ | Trv_ref _)) => undo
              | None , (_, Tnamed cls) =>
                  Akeep_obj (Tnamed cls) (_global (resolve:=σ) nm)
                    (Fstatic_set nm SSnone (Fret Rdone), KFunwind tu ty p false FreeTemps.id :: K)
              (* The storage of an array. *)
              | _ , _ => Agap
              end
          | _ => Agap
          end
      (* subobjects *)
      (* The temporaries are in the frame [KFparts]. *)
      | KFeach _ _ _ _ | KFinitlist _ _ _ _ _ _ _ | KFarrloop _ _ _ _ _ _ _ _ => pass
      (* C++ destroys the parts in the reverse order of their construction.
         For an array, Clang and GCC destroy the temporaries of the elements
         before the elements that are complete
         (<https://github.com/SkyLabsAI/BRiCk/issues/780>,
         <https://github.com/SkyLabsAI/BRiCk/issues/781>). *)
      | KFparts tu arr ps cur =>
          let ps := match done , cur with
                    | true , Some c => PTobj c.1 c.2 :: ps
                    | _ , _ => ps
                    end in
          let is_free pt := match pt with PTfree _ => true | _ => false end in
          let has_temp := existsb (fun pt => match pt with
                                             | PTfree f => negb (is_id f)
                                             | _ => false
                                             end) ps in
          let K' := KFunwind tu ty p false FreeTemps.id :: K in
          if arr && has_temp then
            Achoice (Fparts tu ps, K')
                    (Fparts tu (List.filter is_free ps ++
                                List.filter (fun pt => negb (is_free pt)) ps), K')
          else Atau (Fparts tu ps, K')
      | KFinits _ _ cls q its => undo cls q (length its) done
      | KFctor cls q => undo cls q O true
      (* functions *)
      | KFcall _ consts => run (Fmutables consts)
      (* destructors: the other subobjects ([except.ctor]/3) *)
      | KFdtor cls q =>
          match (genv_tu σ).(types) !! cls with
          | Some (Gstruct st) => run (Fdmembers cls q (dtor_items_c σ cls st))
          | _ => Agap
          end
      | KFdmember cls q its => run (Fdmembers cls q its)
      | KFdtor_union cls q =>
          Aclose_union cls q (Funwind tu ty p false FreeTemps.id, K)
      | KFdtor_ret t q => Afree_obj t q (Funwind tu ty p false FreeTemps.id, K)
      (* The storage of a new-expression, before the temporaries. *)
      | KFnew_ret _ f =>
          if done then Agap else
          match K with
          | KFnew_guard tu' c nargs st :: K' =>
              plan_new_undo tu' c nargs st (KFunwind tu ty p false f :: K')
          | _ => next f
          end
      | KFnew_guard _ _ _ _ => next FreeTemps.id
      (* handlers *)
      | KFtry tu' ρ rethrow hs => plan_handlers tu' ρ rethrow hs tu ty p K
      | KFhandler tu' t q _ =>
          if bool_decide (p = q) then next FreeTemps.id
          else run (Ffree tu' (exn_release t q K))
      | _ => Agap
      end.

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
          else Agap
      | Fdiscard tu ρ e => plan_discard tu ρ e K
      | Fbf tu ρ e => plan_bf σ tu ρ e K
      | Finitialize tu ρ qty p e => plan_initialize tu ρ (arr_norm qty) p e K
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
      | Fdecl tu ρ d => plan_decl tu ρ (arr_norm_decl d) K
      | Ffree tu free => plan_free tu free K
      | Fapply2 o r1 r2 free => plan_apply2 o r1 r2 free K
      | Fcall ft fp args => plan_call ft fp args K
      | Fvcall tq cls fn fty this args => plan_vcall tq cls fn fty this args K
      | Fconst from to p ty => plan_const from to p ty K
      | Fbind ts args ρ consts body ret => plan_bind ts args ρ consts body ret K
      | Fmutables consts => plan_mutables consts K
      | Fbuiltin op rty pending vs =>
          match pending with
          | (t, p) :: pending =>
              (* The read of an indeterminate value is undefined behavior. *)
              Aload (obj_type t) p (fun v =>
                if init_checked (obj_type t) && bool_decide (v = Vundef) then (Fstuck, K)
                else (Fbuiltin op rty pending (v :: vs), K))
          | nil =>
              match op , rev vs with
              | BOalloc ak , Vint n :: _ =>
                  if bool_decide (0 <= n)%Z then
                    Aalloc_storage ak (Z.to_N n) (fun p => (Fbuiltin_res rty (Vptr p), K))
                  else Agap
              | BOalloc _ , _ => Agap
              | BOdealloc ak sized , Vptr p :: args =>
                  if bool_decide (p = nullptr) then Atau (Fbuiltin_res rty Vundef, K)
                  else
                    match sized , args with
                    | false , _ => Afree_storage ak None p (Fbuiltin_res rty Vundef, K)
                    | true , Vint n :: _ =>
                        Afree_storage ak (Some (Z.to_N n)) p (Fbuiltin_res rty Vundef, K)
                    | true , _ => Agap
                    end
              | BOdealloc _ _ , _ => Agap
              | BOva_end , [Vptr ap] =>
                  Ava (VAend (call_depth K) ap) (fun _ => (Fbuiltin_res rty Vundef, K))
              | BOva_copy , [Vptr dst; Vptr src] =>
                  Ava (VAcopy (call_depth K) dst src) (fun _ => (Fbuiltin_res rty Vundef, K))
              | (BOva_end | BOva_copy) , _ => Agap
              | BOmem f , args => Amem_fn f args (fun v => (Fbuiltin_res rty v, K))
              | _ , _ =>
                  Apure (fun c' => exists v,
                    m_builtin σ op (rev vs) v /\ c' = (Fbuiltin_res rty v, K))
              end
          end
      | Fstores ty c p items =>
          match items with
          | nil => Atau (Fret (Rtemps 1), K)
          | (i, v) :: items =>
              Astore ty c (p .[ ty ! Z.of_N i ]) v (Fstores ty c p items, K)
          end
      | Fbuiltin_res rty v =>
          Aalloc (obj_type rty) (fun p =>
            (Fret (Rval v 1), KFinit_store (obj_type rty) false p :: KFthen_ret (Robj p) :: K))
      | Fconst_each from to parts =>
          match parts with
          | nil => Atau (Fret Rdone, K)
          | pty :: parts =>
              Atau (Fconst from to pty.1 pty.2, KFthen (Fconst_each from to parts) :: K)
          end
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
          | None => Agap
          end
      (* Success or loop, as [Acheck_obj]: the incomplete machine does not
         support the case that the memory has no object for [ty]. The loop
         is an alternative of each step. The complete machine has only the
         success: the memory must have an object for each type that a
         program can name. *)
      | Ftypeinfo ty t free =>
          Amem (fun m c' =>
            or_incomplete
              (exists p, mem_type_info σ m ty t p /\ c' = (Fret (Rloc p free), K))
              (c' = (Floop, K)))
      | Ffree_storage ak p r => Afree_storage ak None p (Fret r, K)
      | Fdealloc op ty sz p r => Adiff (plan_dealloc op ty sz p r K)
      | Fend_new md ty p f => Aend_new md ty p (fun _ => (f, K))
      | Fforward ak pp psz f =>
          Amem (fun m c' => exists p n,
            mem_load σ m (Tptr Tvoid) pp (Vptr p) /\
            mem_load σ m (abi.size_t_type (genv_tu σ).(abi)) psz (Vint n) /\
            (p = nullptr \/ exists m', mem_free_storage σ m ak (Some (Z.to_N n)) p m') /\
            c' = (f, K))
      | Fdelete op ty ety sz ov p r =>
          let tu := genv_tu σ in
          Aend_new ENdelete ty p (fun ps =>
            (Ffree tu (FreeTemps.delete None ty p),
             KFthen (Fdealloc op ety sz (array_storage ov ps) r) :: K))
      | Fopen_union cls oi p f => Aopen_union cls oi p (f, K)
      | Fbindings tu ρi ds ρ free => plan_bindings tu ρi ds ρ free K
      | Fvctor tu cls cnd this ps => plan_vctor_start tu cls cnd this ps K
      | Fvbind ts args ρ consts tu items => plan_vbind ts args ρ consts tu items K
      | Fvb_inits tu ρ items => plan_vb_inits tu ρ items K
      | Fbase_ctor tu ρ b pb e => plan_base_ctor tu ρ b pb e K
      | Fvb_ident enter cls p f => Avb_ident enter cls p (f, K)
      | Fident op cls p f => Aident op cls p (f, K)
      | Fvdestroy tu cls p whole => plan_vdestroy tu cls p whole K
      | Fvb_dtors tu cls p vbs => plan_vb_dtors tu cls p vbs K
      | Ffree_obj ty p => Afree_obj ty p (Fret Rdone, K)
      | Funwind tu ty p done free =>
          if unwind_ends ty p false K then Atau (Fterminate, K) else
          match free , K with
          | FreeTemps.id , fr :: K => plan_unwind tu ty p done fr K
          | _ , _ =>
              Atau (Ffree tu free, KFunwind tu ty p done FreeTemps.id :: K)
          end
      | Fparts tu ps => plan_parts tu ps K
      | Fterminate => Agap
      | Fvimpl tq fty this args r => plan_vimpl tq fty this args r K
      | Farrloop tu ρ ety trg init idxp ixs free =>
          let ity := abi.size_t_type tu.(abi) in
          match ixs with
          | nil => Afree ity idxp (Fret (Rtemps free), K)
          | i :: ixs =>
              Astore ity false idxp (Vint (Z.of_N i))
                (Finitialize tu ρ ety (trg .[ erase_qualifiers ety ! Z.of_N i ]) init,
                 KFarrloop tu ρ ety trg init idxp ixs free ::
                   parts_start tu true (trg .[ erase_qualifiers ety ! Z.of_N i ], ety) free K)
          end
      | Fstatic_set nm st f => Astatic_set nm st (f, K)
      (* The parameter of a defaulted copy or move operation is a
         reference: the machine reads it as [read_decl] does. *)
      | Fucopy_ref cls srcp dst asg =>
          Aload (Tref (Tnamed cls)) srcp (fun v =>
            match v with
            | Vptr src => (Fucopy cls src dst asg, K)
            | _ => (Fgap, K)
            end)
      | Fucopy cls src dst asg =>
          Acopy_union cls src dst
            (if asg then
               (Fbuiltin_res (Tref (Tnamed cls)) (Vptr dst), K)
             else (Fret Rdone, KFcallee Tvoid Normal :: K))
      | Floop => Aloop
      | Funsupported => Aunsupported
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
          or_incomplete (mem_claim_array σ m ty n p m' /\ c' = c1) (c' = c /\ m' = m)
      | Aalloc_obj ty k =>
          (exists p, mem_alloc_obj σ m ty p m' /\ c' = k p) \/ (c' = c /\ m' = m)
      | Aclaim_obj ty p c1 =>
          or_incomplete (mem_claim_obj σ m ty p m' /\ c' = c1) (c' = c /\ m' = m)
      | Acheck_obj ty p c1 =>
          or_incomplete ((exists m1, mem_claim_obj σ m ty p m1) /\ c' = c1 /\ m' = m)
            (c' = c /\ m' = m)
      | Afree_obj ty p c1 => mem_free_obj σ m ty p m' /\ c' = c1
      | Aabandon p c1 => mem_abandon σ m p m' /\ c' = c1
      | Akeep_obj ty p c1 => mem_keep_obj σ m ty p m' /\ c' = c1
      | Aopen_struct cls p c1 => mem_open_struct σ m cls p m' /\ c' = c1
      | Aclose_struct cls p c1 => mem_close_struct σ m cls p m' /\ c' = c1
      | Aident op cls p c1 =>
          match op with
          | IOinit =>
              or_incomplete (mem_identity σ m op cls p m' /\ c' = c1) (c' = c /\ m' = m)
          | _ => mem_identity σ m op cls p m' /\ c' = c1
          end
      | Aatom ty op k => exists w, atom_step σ m ty op m' w /\ c' = k w
      | Abf_store p cls run f z c1 => mem_bf_store σ m p cls run f z m' /\ c' = c1
      | Anew ty ps k =>
          or_incomplete (exists pobj, mem_new_obj σ m ty ps pobj m' /\ c' = k pobj)
            (c' = c /\ m' = m)
      | Aalloc_storage ak n k =>
          (exists p, mem_alloc_storage σ m ak n p m' /\ c' = k p) \/ (c' = c /\ m' = m)
      | Afree_storage ak osz p c1 => mem_free_storage σ m ak osz p m' /\ c' = c1
      | Aend_new md ty p k => exists ps, mem_end_new σ m md ty p ps m' /\ c' = k ps
      | Aopen_union cls oi p c1 => mem_open_union σ m cls oi p m' /\ c' = c1
      | Aclose_union cls p c1 => mem_close_union σ m cls p m' /\ c' = c1
      | Acopy_union cls src dst c1 => mem_copy_union σ m cls src dst m' /\ c' = c1
      | Astatic_set nm st c1 => mem_static_set σ m nm st m' /\ c' = c1
      | Amem_fn f vs k => exists v, mem_fn_run σ m f vs v m' /\ c' = k v
      | Avbases cls p k => exists vps, mem_vbases σ m cls p vps m' /\ c' = k vps
      | Avb_ident enter cls p c1 => mem_vb_identity σ m enter cls p m' /\ c' = c1
      | Ava op k => exists v, mem_va σ m op v m' /\ c' = k v
      | Aassume φ c1 => (φ /\ c' = c1 /\ m' = m) \/ (~ φ /\ c' = c /\ m' = m)
      | Acheck φ c1 =>
          (φ /\ c' = c1 /\ m' = m) \/ (~ φ /\ c' = (Funsupported, c1.2) /\ m' = m)
      | Aloop => c' = c /\ m' = m
      | Aunsupported => False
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

#[global] Arguments cpp_lang {_ _} _.

(** ** The default variant

The incomplete machine is the default variant: a term that does not give the
variant is about the incomplete machine. Thus the files of the soundness
proof and [adequacy.v] are about [complete = false]. A term about the
complete machine gives the variant: [plan (CF:=complete_machine) σ c]. *)
#[global] Instance incomplete_machine : MachineVariant := false.
Definition complete_machine : MachineVariant := true.

(** ** Determinism of the primitive operations

The rules of the logic give one result for each operator ("NOTE the following
axioms assume that [eval_binop] is deterministic", in [expr.v]). BRiCk gives
these operators as parameters with introduction rules only, thus their
determinism is an assumption about the instance of that interface. The bits of
a NaN are an exception: the operators give one NaN, and the machine then has a
step to each NaN that the program can give ([KFany_nan], [m_any_nan]). *)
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
