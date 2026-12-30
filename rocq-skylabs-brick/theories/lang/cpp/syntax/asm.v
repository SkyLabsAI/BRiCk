(*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)

(** * Syntactic conditions on assembly blocks

    The rules for assembly blocks ([logic/asm.v]) need these conditions:
    [asm_operands_pure] and [asm_outputs_stable], and the rule for volatile blocks
    also needs [asm_volatile]. *)
Require Import skylabs.prelude.base.
Require Import skylabs.prelude.pstring.
Require Import skylabs.lang.cpp.syntax.core.
Require Import skylabs.lang.cpp.syntax.types.

(** [asm_volatile volatile outs] holds if an assembly block [Sasm _ volatile _
    outs _] is volatile. The compiler can remove, repeat or merge a block that
    is not volatile. Without the keyword <<volatile>>, a block is volatile if it
    has no output operands
    (<https://gcc.gnu.org/onlinedocs/gcc/Extended-Asm.html#Volatile-1>,
    <https://gcc.gnu.org/onlinedocs/gcc/Basic-Asm.html>). Clang agrees: it
    marks such a block as <<sideeffect>> in LLVM IR. *)
Definition asm_volatile (volatile : bool) (outs : list (ident * Expr)) : bool :=
  volatile || if outs is [] then true else false.

(** [asm_reads constraint] holds if a block reads the output with this constraint
    ([+]). It does not get the old value of any other output, and it must write
    all outputs. For <<x = 7; asm("..." : "=m"(x) : ...)>>, GCC removes the store
    of 7. [constraint] is the string in the AST: neither a symbolic name nor the
    name of a register contains [+]. *)
Definition asm_reads (constraint : ident) : bool :=
  pstring.contains "+"%pstring constraint.

(** [no_vla t] holds if [t] contains no variable-length array. The evaluation of
    the bound of such an array can have a side effect, for example in
    <<sizeof(int[n++])>>. It is [false] for types that this function does not
    know. *)
Fixpoint no_vla (t : type) : bool :=
  match t with
  | Tnum _ _ | Tchar_ _ | Tbool | Tfloat_ _ | Tnullptr | Tvoid
  | Tnamed _ | Tenum _ | Tarch _ _ => true
  | Tptr t | Tref t | Trv_ref t | Tarray t _ | Tincomplete_array t
  | Tqualified _ t | Trealigned _ t => no_vla t
  | Tmember_pointer t1 t2 => no_vla t1 && no_vla t2
  | _ => false
  end.

(** [asm_pure e] holds if the evaluation of [e] has no side effect. It is
    [false] for each expression that this function does not know, and for all
    calls. BRiCk treats volatile objects as ordinary memory, so a read of one is
    no side effect here.

    The operand of <<sizeof>> or <<alignof>> must also be pure: C++ does not
    evaluate it, but GCC evaluates the bounds of all variable-length arrays in
    it, for example in <<sizeof(sizeof(int[n++]))>>. This check is not complete,
    because cpp2v simplifies types: <<sizeof(decltype(sizeof(int[n++])))>> is
    <<sizeof(unsigned long)>> in the AST. The rules for <<sizeof>> have the same
    problem
    (<https://github.com/SkyLabsAI/BRiCk/issues/793>). *)
Fixpoint asm_pure (e : Expr) : bool :=
  match e with
  | Evar _ _ | Eglobal _ _ | Eglobal_member _ _ | Eenum_const _ _ | Ethis _
  | Echar _ _ | Estring _ _ | Eint _ _ | Ebool _ | Efloat _ _ | Enull
  | Eoffsetof _ _ _ => true
  | Esizeof (inl t) _ | Ealignof (inl t) _ => no_vla t
  | Eexplicit_cast _ t e => no_vla t && asm_pure e
  | Eunop _ e _ | Ederef e _ | Eaddrof e | Emember _ e _ _ _ | Ebitfield _ e _ _
  | Ecast _ e | Eimplicit e | Eandclean e | Ebf_andclean e | Ebf_glvalue e
  | Ematerialize_temp e _ | Esizeof (inr e) _ | Ealignof (inr e) _ => asm_pure e
  | Ebinop _ e1 e2 _ | Esubscript e1 e2 _
  | Eseqand e1 e2 | Eseqor e1 e2 | Ecomma e1 e2 | Ebf_comma e1 e2 =>
      asm_pure e1 && asm_pure e2
  | Eif e1 e2 e3 _ | Ebf_if e1 e2 e3 _ => asm_pure e1 && asm_pure e2 && asm_pure e3
  | _ => false
  end.

(** [asm_operands_pure outs ins] holds if no operand of [Sasm _ _ ins outs _] has
    a side effect. The order of the evaluation of the operands is not specified
    (<https://gcc.gnu.org/bugzilla/show_bug.cgi?id=93944>), and the compilers
    differ:
    - In <<asm("addl %1, %0" : "+r"(x) : "r"(f()))>>, clang reads <<x>> for the
      block before the call of <<f>>, and GCC reads it after the call. The same
      holds for an input of class type.
    - In <<asm("" :: "r"(x = 1), "r"(x = 2))>>, both operands are 2 with GCC.
    - In <<asm("" :: "I"((f(), 5)))>> for x86, clang does not call <<f>>, because
      the constraint allows only a constant
      (<https://github.com/SkyLabsAI/BRiCk/issues/794>). GCC calls it.
    Without side effects, the order of the operands does not matter. But the
    block itself changes the outputs, see [asm_outputs_stable]. *)
Definition asm_operands_pure (outs ins : list (ident * Expr)) : bool :=
  forallb (fun op => asm_pure op.2) (outs ++ ins).

(** [asm_memory_only s] holds if [s], the string of an operand (see [Sasm]), has
    the constraint <<m>> and no other: the operand is in memory. The function
    skips the symbolic name and the register. It is [false] for the constraints
    that it does not know, for example <<Q>>, which is a memory operand for Arm,
    and a register for x86. *)
Definition asm_memory_only (s : ident) : bool :=
  let one_of (set : PrimString.string) (c : PrimString.char63) : bool :=
    existsb (PrimInt63.eqb c) (PrimStringAxioms.to_list set) in
  let fix after_space (cs : list PrimString.char63) :=
    match cs with
    | [] => []
    | c :: cs => if one_of " " c then cs else after_space cs
    end%pstring in
  let skip (open : PrimString.string) (cs : list PrimString.char63) :=
    if cs is c :: _ then if one_of open c then after_space cs else cs else cs in
  let cs := skip "{"%pstring (skip "["%pstring (PrimStringAxioms.to_list s)) in
  existsb (one_of "m"%pstring) cs && forallb (one_of "=+&m"%pstring) cs.

(** [asm_scalar_variable e] holds if [e] is the name of a variable of scalar
    type, and not of a reference. No other variable determines the address of
    such an object. A structured binding is not a variable here: cpp2v prints it
    as <<*&x>>. *)
Definition asm_scalar_variable (e : Expr) : bool :=
  match e with
  | Evar _ t | Eglobal _ t => is_scalar_type t
  | _ => false
  end.

(** [asm_outputs_stable outs clobbers] holds if the compiler stores each output at
    the address that it had before the block. The rule evaluates all addresses
    before the block. But GCC can compute the address of an output in a register
    after the block, when it stores the result
    (<https://github.com/SkyLabsAI/BRiCk/issues/842>):
<<
      void f(long *p) {
        asm volatile("addq $8, %0; movq $77, %1" : "+&r"(p), "=&r"( *p) :: "cc");
      }
>>
    GCC writes 77 to [p[1]], and clang to [p[0]]. With optimizations, GCC also
    does this
    - for the outputs <<"+m"(p), "=&r"(p[1])>>;
    - for the only output <<"=&r"(p[1])>>, if the block changes [p] through its
      address and has the clobber <<"memory">>;
    - for the output <<*q>>, if [q] is equal to the old [p]. So a condition on the
      variables that occur in the outputs is not sufficient.

    Thus each output that can be in a register must be a scalar variable. There is
    one exception: a block with only one output and without the clobber
    <<"memory">> changes nothing else. An output that must be in memory can be any
    object, also if the block changes what its address depends on: the block gets
    the address. The program can use a local variable as output, and copy it after
    the block. *)
Definition asm_outputs_stable (outs : list (ident * Expr)) (clobbers : list ident) : bool :=
  (if outs is [_] then negb (existsb (fun c => bool_decide (c = "memory"%pstring)) clobbers)
   else false) ||
  forallb (fun op => asm_memory_only op.1 || asm_scalar_variable op.2) outs.
