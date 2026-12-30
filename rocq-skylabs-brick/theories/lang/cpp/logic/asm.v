(*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)

(** * Inline assembly

    [wp_asm] is the weakest precondition of one execution of an assembly block.
    It is abstract, and no axiom proves it: BRiCk has no semantics of assembly
    code. A proof gets it only from an assumed specification of the block.

    There are two rules for an assembly block ([Sasm]). Both evaluate the
    operands first:
    - [wp_asm_volatile] is for volatile blocks. The program executes such a block
      one time, so the rule needs [wp_asm]. A proof gets it from [asm_spec]
      ([specs/asm_spec.v]).
    - [wp_asm_nonvolatile] is for all blocks. It needs [wp_asm_fun], which says
      that the block is a function of its operands ([asm_fun_spec]).

    The conditions of the rules are in [syntax/asm.v]:
    - [asm_volatile], only for [wp_asm_volatile]: the block has the keyword
      <<volatile>>, or it has no outputs.
    - [asm_operands_pure]: no operand has a side effect. Compilers do not agree
      on the evaluation of such operands. The program can evaluate the operand
      before the block and store the result in a local variable.
    - [asm_outputs_stable]: each output that can be in a register is a scalar
      variable, or the block changes nothing else. GCC can compute the address of
      such an output after the block
      (<https://github.com/SkyLabsAI/BRiCk/issues/842>). The program can use a
      local variable and copy it after the block.

    ** What an assumption about a block says

    Who assumes a specification of a block must justify it for the compiled
    code, at each block with the same code, operands and clobbers. Thus the
    specification must account for:
    - the target architecture and the assembler syntax (<<-masm>>). They are
      not in the AST.
    - the clobbers. The precondition can give the block memory other than its
      operands only if <<"memory">> is a clobber, and the block can change only
      its outputs and the clobbers
      (<https://gcc.gnu.org/onlinedocs/gcc/Extended-Asm.html>). Without this
      clobber, the compiler can also move other memory accesses across the
      block. Basic <<asm>> does not have this clobber: it can access memory with
      GCC, but not with clang
      (<https://github.com/SkyLabsAI/BRiCk/issues/844>).
    - each choice of registers and memory that the constraints permit. Without
      <<&>>, an output can be in the register of an input, or in a register of the
      address of a memory operand. For example, in <<"+r"(p), "=m"( *p)>>, the
      register of <<%0>> can be the address of <<%1>>.
    - the accesses to an output with a register constraint. The compiler writes
      the object after the block, with an ordinary store. Only the access to an
      operand with a memory constraint can be atomic.
    - an input with a constraint that permits memory, for example <<"rm"( *p)>> or
      <<"g"(x)>>. The specification gets the value before the block, but GCC can
      give the block the memory of the object. If the block first writes to this
      memory and then reads the operand, it reads the new value.
    - the stack. A block that uses <<push>> or <<call>> can change local variables
      of the function: on x86-64, the compiler can put them below the stack
      pointer (the red zone), except with <<-mno-red-zone>>. The clobber
      <<"memory">> does not change this.
    - the old values of the outputs. The block gets them only for constraints with
      [+] ([asm_reads]). It must write all other outputs, on each path.
    - register variables (see [Sasm]). BRiCk models them as ordinary variables.
      This is correct for clang if the variable is local: clang copies the value
      to the register only at the block. It is not sound for GCC, where a
      function call or another block that clobbers the register can change the
      variable, and not for global register variables
      (<https://github.com/SkyLabsAI/BRiCk/issues/785>).

    ** Blocks that are not volatile

    The compiler does not have to execute such a block where the program does
    (<https://gcc.gnu.org/onlinedocs/gcc/Extended-Asm.html#Volatile-1>):
    - It can remove the block if the program does not use the outputs. GCC does
      this also if <<"memory">> is a clobber.
    - It can replace two equal blocks by one, and move a block out of a loop.
    - It can execute the block where the program does not. For
      <<if (y != 0) asm("cltd; idivl %3" : ...)>> in a loop, GCC 9.4 executes the
      division before the loop, also if [y] is 0. The GCC developers say that a
      block that is not volatile must be safe for such inputs
      (<https://gcc.gnu.org/bugzilla/show_bug.cgi?id=102150>). GCC 15 does not
      do this.

    These changes do not matter if the block is a function of its operands. Thus
    who assumes an [asm_fun_spec] must justify these points for all values of the
    operands, also where the program does not execute the block:
    - The block finishes, without a trap ([asm_movable]). In particular, this must
      not depend on facts that hold only where the program executes the block, for
      example that the processor has a feature.
    - It accesses no memory except its operands, also if <<"memory">> is a clobber.
    - Each result is a valid value of the type of the output, also if the
      specification says nothing else about it. For example, a [bool] is 0 or 1,
      and a pointer is valid and aligned.
    - The results are related to the operands as specified.

    A block that can trap must be <<volatile>>. The rule cannot check this for a
    block that a proof does not reach
    (<https://github.com/SkyLabsAI/BRiCk/issues/800>). *)

Require Import skylabs.iris.extra.proofmode.proofmode.

Require Import skylabs.lang.cpp.syntax.
Require Export skylabs.lang.cpp.syntax.asm.
Require Import skylabs.lang.cpp.semantics.
Require Import skylabs.lang.cpp.logic.pred.
Require Import skylabs.lang.cpp.logic.path_pred.
Require Import skylabs.lang.cpp.logic.heap_pred.
Require Import skylabs.lang.cpp.logic.wp.
Require Import skylabs.lang.cpp.logic.const.
Require Import skylabs.lang.cpp.logic.destroy.

(** The signature of the operands of a block: for each operand,
    - its constraint, with the symbolic name and the register (see [Sasm]);
    - the type of its expression. It selects the operand size in the code
      (<<%0>> can be <<%al>>, <<%eax>> or <<%rax>>). It is a reference type if the
      expression is a glvalue: then the block gets the address of an object. *)
Definition asm_signature (ops : list (ident * Expr)) : list (ident * decltype) :=
  List.map (fun op => (op.1, decltype_of_expr op.2)) ops.

(** ** The operands of a block that is a function of its operands *)
Section operands.
  Context `{Σ : cpp_logic} {σ : genv}.

  (** [asm_operands cell sig vs cs]: for each operand, [cell] relates its
      constraint and type in the signature, its value ([wp_asm_operand]) and its
      content. *)
  Fixpoint asm_operands {A} (cell : ident * decltype -> val -> A -> mpred)
      (sig : list (ident * decltype)) (vs : list val) (cs : list A) : mpred :=
    match sig, vs, cs with
    | [], [], [] => emp
    | op :: sig, v :: vs, c :: cs => cell op v c ** asm_operands cell sig vs cs
    | _, _, _ => False
    end.

  (** The object of an output before the block. The content is the value if the
      block reads it ([asm_reads]), and [None] if not: then the object can be
      uninitialized. *)
  Definition asm_old (op : ident * decltype) (v : val) (c : option val) : mpred :=
    match op.2, v with
    | Tref t, Vptr p | Trv_ref t, Vptr p =>
        match asm_reads op.1, c with
        | true, Some w => p |-> primR (erase_qualifiers t) 1$m w
        | false, None => p |-> anyR (erase_qualifiers t) 1$m
        | _, _ => False
        end
    | _, _ => False
    end.

  (** The object of an output after the block. *)
  Definition asm_new (op : ident * decltype) (v : val) (w : val) : mpred :=
    match op.2, v with
    | Tref t, Vptr p | Trv_ref t, Vptr p => p |-> primR (erase_qualifiers t) 1$m w
    | _, _ => False
    end.

  (** An input: the content of an object in memory, that the block can read, or
      the value of a prvalue. For a prvalue, the fraction has no meaning. *)
  Definition asm_input (op : ident * decltype) (v : val) (c : cQp.t * val) : mpred :=
    match op.2, v with
    | Tref t, Vptr p | Trv_ref t, Vptr p => p |-> primR (erase_qualifiers t) c.1 c.2
    | Tref _, _ | Trv_ref _, _ => False
    | t, _ => [| v = c.2 |] ** [| ~~ is_raw v |] ** has_type v t
    end.

  (** The type of an operand: the type of the object for a glvalue. *)
  Definition asm_type (t : decltype) : type :=
    match t with
    | Tref t | Trv_ref t => erase_qualifiers t
    | _ => t
    end.

  (** [asm_results outs ins R]: for all operands that have their types, [R]
      permits some results that have the types of the outputs. Without this
      condition, a specification of a block that never finishes could permit no
      result. But the compiler can remove the block, and then the program
      continues. *)
  Definition asm_results (outs ins : list (ident * decltype))
      (R : list (option val) -> list val -> list val -> Prop) : Prop :=
    forall olds cs,
      Forall2 (fun op c =>
          if c is Some w then has_type_prop w (asm_type op.2) /\ ~~ is_raw w else True)
        outs olds ->
      Forall2 (fun op c => has_type_prop c (asm_type op.2) /\ ~~ is_raw c) ins cs ->
      exists news,
        Forall2 (fun op w => has_type_prop w (asm_type op.2) /\ ~~ is_raw w) outs news /\
        R olds cs news.
End operands.

Module Type ASM_SIG
    (Import WPE : WPE_SIG)
    (Import CONST : CONST_SIG)
    (Import DESTROY : DESTROY_F WPE CONST).

  (** [wp_asm code sig clobbers vs Q]: the weakest precondition of one execution
      of an assembly block. [sig] is the signature of the operands and [vs] are
      their values: the address of the object for a reference type. Both have the
      order of the numbers in the code: <<%0>> is the first output, and the
      inputs follow the outputs. *)
  Parameter wp_asm : forall `{Σ : cpp_logic} {σ : genv}
    (code : PrimString.string) (sig : list (ident * decltype)) (clobbers : list ident)
    (vs : list val) (Q : epred), mpred.

  Section with_resolver.
    Context `{Σ : cpp_logic} {σ : genv}.

    Axiom wp_asm_frame : forall code sig clobbers vs (Q Q' : epred),
        Q -* Q' |-- wp_asm code sig clobbers vs Q -* wp_asm code sig clobbers vs Q'.

    Axiom wp_asm_shift : forall code sig clobbers vs (Q : epred),
        (|={top}=> wp_asm code sig clobbers vs (|={top}=> Q))
        |-- wp_asm code sig clobbers vs Q.

    (** The block gets the value of a prvalue, and the address of a glvalue.
        These operands are glvalues: outputs, inputs that must be in memory
        (<<"m">>), and inputs of class type that are not prvalues. For the last
        ones, the block gets the address here, but <<"r"(c)>> puts the bytes of
        the object in the register. Clang converts the other inputs to prvalues.
        [wp_glval] has no rule for a bit-field, so a bit-field output has no
        semantics. *)
    Definition wp_asm_operand (tu : translation_unit) (ρ : region) (e : Expr)
        (Q : val -> FreeTemps -> epred) : mpred :=
      match valcat_of e with
      | Prvalue => wp_operand tu ρ e Q
      | _ => wp_glval tu ρ e (fun p => Q (Vptr p))
      end.

    (** The rule evaluates the operands from left to right, before the block. The
        order does not matter, because no operand has a side effect
        ([asm_operands_pure]), and the compiler stores each output at the address
        that it had before the block ([asm_outputs_stable]). The temporaries are
        destroyed after the block, before the next statement. *)
    Axiom wp_asm_volatile : forall tu ρ code volatile ins outs clobbers (Q : Kpred),
        asm_volatile volatile outs = true ->
        asm_operands_pure outs ins = true ->
        asm_outputs_stable outs clobbers = true ->
        |> (letI* vs, free :=
              seqs (List.map (fun op => wp_asm_operand tu ρ op.2) (outs ++ ins)) in
            wp_asm code (asm_signature (outs ++ ins)) clobbers vs
              (interp tu free (Q Normal)))
        |-- wp tu ρ (Sasm code volatile ins outs clobbers) Q.

    (** [asm_movable code sig clobbers]: the compiler can execute the assembly
        blocks with this code, operand signature and clobbers at each place in the
        program, for all operands (see the start of this file). This is no
        consequence of an [asm_spec], which can have preconditions. *)
    Parameter asm_movable : forall (code : PrimString.string)
      (sig : list (ident * decltype)) (clobbers : list ident), Prop.

    (** [asm_fun_spec code outs ins clobbers R]: an assembly block with this code,
        these signatures of the outputs and the inputs, and these clobbers is a
        function of its operands. [R olds cs news] relates
        - the values of the outputs before the block, [None] if the block does not
          read them;
        - the values of the inputs (the content of an input in memory);
        - the values of the outputs after the block.
        [R] must hold for each execution of the block, with all contents of the
        operands. It cannot exclude inputs, but it can say nothing about the
        results for them. For example, for
        <<asm("leal (%1, %2), %0" : "=r"(r) : "r"(x), "r"(y))>>:
<<
        fun _ cs news =>
          if cs is [Vint x; Vint y]
          then has_type_prop (Vint (x + y)) Tint -> news = [Vint (x + y)]
          else True
>>
     *)
    Definition asm_fun_spec (code : PrimString.string)
        (outs ins : list (ident * decltype)) (clobbers : list ident)
        (R : list (option val) -> list val -> list val -> Prop) : mpred :=
      [| asm_movable code (outs ++ ins) clobbers |] ** [| asm_results outs ins R |] **
      □ Forall ovs olds ivs ics,
          asm_operands asm_old outs ovs olds -* asm_operands asm_input ins ivs ics -*
          wp_asm code (outs ++ ins) clobbers (ovs ++ ivs)
            (Exists news, [| R olds (snd <$> ics) news |] **
               asm_operands asm_new outs ovs news ** asm_operands asm_input ins ivs ics).

    (** [wp_asm_fun code outs ins clobbers vs Q]: the block is a function of its
        operands, and [Q] holds for all results that its specification permits. *)
    Definition wp_asm_fun (code : PrimString.string)
        (outs ins : list (ident * decltype)) (clobbers : list ident)
        (vs : list val) (Q : epred) : mpred :=
      Exists R ovs olds ivs ics,
        [| vs = ovs ++ ivs |] ** asm_fun_spec code outs ins clobbers R **
        asm_operands asm_old outs ovs olds ** asm_operands asm_input ins ivs ics **
        (Forall news, [| R olds (snd <$> ics) news |] -*
           asm_operands asm_new outs ovs news -* asm_operands asm_input ins ivs ics -* Q).

    (** The rule for a block that is a function of its operands. The block does not
        have to be volatile: see the start of this file. *)
    Axiom wp_asm_nonvolatile : forall tu ρ code volatile ins outs clobbers (Q : Kpred),
        asm_operands_pure outs ins = true ->
        asm_outputs_stable outs clobbers = true ->
        |> (letI* vs, free :=
              seqs (List.map (fun op => wp_asm_operand tu ρ op.2) (outs ++ ins)) in
            wp_asm_fun code (asm_signature outs) (asm_signature ins) clobbers vs
              (interp tu free (Q Normal)))
        |-- wp tu ρ (Sasm code volatile ins outs clobbers) Q.
  End with_resolver.

End ASM_SIG.

(** The parameter and axioms of BRiCk. *)
Module Export ASM <: ASM_SIG WPE const destroy.
  Include ASM_SIG WPE const destroy.
End ASM.

Section with_resolver.
  Context `{Σ : cpp_logic} {σ : genv}.

  #[global] Instance: Params (@wp_asm) 8 := {}.
  #[global] Instance wp_asm_mono code sig clobbers vs :
    Proper (bi_entails ==> bi_entails) (wp_asm code sig clobbers vs).
  Proof. intros Q Q' HQ. iApply wp_asm_frame. by iApply HQ. Qed.
  #[global] Instance wp_asm_flip_mono code sig clobbers vs :
    Proper (flip bi_entails ==> flip bi_entails) (wp_asm code sig clobbers vs).
  Proof. intros Q Q' HQ. exact: wp_asm_mono. Qed.
  #[global] Instance wp_asm_proper code sig clobbers vs :
    Proper (equiv ==> equiv) (wp_asm code sig clobbers vs).
  Proof. intros Q Q' HQ. by split'; apply: wp_asm_mono; rewrite HQ. Qed.

  Lemma fupd_wp_asm code sig clobbers vs Q :
    (|={top}=> wp_asm code sig clobbers vs Q) |-- wp_asm code sig clobbers vs Q.
  Proof.
    rewrite -{2}wp_asm_shift. iIntros ">H !>".
    iApply (wp_asm_frame with "[] H"). by iIntros "$".
  Qed.

  (** A block that is a function of its operands can also be volatile. *)
  Lemma wp_asm_fun_wp_asm code outs ins clobbers vs Q :
    wp_asm_fun code outs ins clobbers vs Q |-- wp_asm code (outs ++ ins) clobbers vs Q.
  Proof.
    iIntros "(%R & %ovs & %olds & %ivs & %ics & -> & (_ & _ & #spec) & OUTS & INS & Q)".
    iApply (wp_asm_frame with "[Q] [OUTS INS]"); last by iApply ("spec" with "OUTS INS").
    iIntros "(%news & HR & OUTS & INS)". iApply ("Q" with "HR OUTS INS").
  Qed.
End with_resolver.
