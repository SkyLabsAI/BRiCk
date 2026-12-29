(*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)

(** * Inline assembly

    [wp_asm_volatile] is the rule for a volatile assembly block ([Sasm]). It
    evaluates the operands, then it needs [wp_asm], the weakest precondition of
    the block. [wp_asm] is abstract, and no axiom proves it: BRiCk has no
    semantics of assembly code. A proof gets it only from an assumed
    specification of the block ([asm_spec] in [specs/asm_spec.v]).

    The rule has three conditions ([syntax/asm.v]):
    - [asm_volatile]: the block has the keyword <<volatile>>, or it has no
      outputs. The compiler can remove, repeat or merge other blocks.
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
    - register variables (see [Sasm]). BRiCk models them as ordinary variables.
      This is correct for clang if the variable is local: clang copies the value
      to the register only at the block. It is not sound for GCC, where a
      function call or another block that clobbers the register can change the
      variable, and not for global register variables
      (<https://github.com/SkyLabsAI/BRiCk/issues/785>). *)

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

Module Type ASM_SIG
    (Import WPE : WPE_SIG)
    (Import CONST : CONST_SIG)
    (Import DESTROY : DESTROY_F WPE CONST).

  (** [wp_asm code sig clobbers vs Q]: the weakest precondition of a volatile
      assembly block. [sig] is the signature of the operands and [vs] are their
      values: the address of the object for a reference type. Both have the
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
End with_resolver.
