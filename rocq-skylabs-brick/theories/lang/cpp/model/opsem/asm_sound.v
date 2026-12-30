(*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)

(** * The rule for assembly blocks at the model

    The machine has no semantics of assembly code: it loops on [Sasm]
    ([Agap]). Thus both rules hold vacuously ([mwp_loop]), and the model
    of [wp_asm] can be [True], as for [wp_builtin] ([wp_model.v]). This shows
    that the parameter and axioms of [logic/asm.v] are consistent with the other
    rules. It is no evidence that they describe the behavior of a compiler. *)

Require Import skylabs.iris.extra.proofmode.proofmode.

Require Import skylabs.lang.cpp.logic.
Require Import skylabs.lang.cpp.model.opsem.sound_base.

Module Type asm_sound_F (Import Mem : OPSEM_MEM) (Import Env : OPSEM_ENV Mem).
Import Env.WPE Env.const Env.destroy.

Definition wp_asm `{Σ : cpp_logic} {σ : genv}
    (code : PrimString.string) (sig : list (ident * decltype)) (clobbers : list ident)
    (vs : list val) (Q : epred) : mpred := True.

Section with_cpp.
  Context {thread_info : biIndex} {Σ : gFunctors} {CL : cpp_logic thread_info Σ}.
  Context {σ : genv}.

  Lemma wp_asm_frame code sig clobbers vs (Q Q' : epred) :
    Q -* Q' |-- wp_asm code sig clobbers vs Q -* wp_asm code sig clobbers vs Q'.
  Proof. by iIntros "_ _". Qed.

  Lemma wp_asm_shift code sig clobbers vs (Q : epred) :
    (|={top}=> wp_asm code sig clobbers vs (|={top}=> Q))
    |-- wp_asm code sig clobbers vs Q.
  Proof. by iIntros "_". Qed.

  Definition wp_asm_operand (tu : translation_unit) (ρ : region) (e : Expr)
      (Q : val -> FreeTemps -> epred) : mpred :=
    match valcat_of e with
    | Prvalue => wp_operand tu ρ e Q
    | _ => wp_glval tu ρ e (fun p => Q (Vptr p))
    end.

  Lemma wp_asm_volatile tu ρ code volatile ins outs clobbers (Q : Kpred) :
    asm_volatile volatile outs = true ->
    asm_operands_pure outs ins = true ->
    asm_outputs_stable outs clobbers = true ->
    |> (letI* vs, free :=
          seqs (List.map (fun op => wp_asm_operand tu ρ op.2) (outs ++ ins)) in
        wp_asm code (asm_signature (outs ++ ins)) clobbers vs
          (interp tu free (Q Normal)))
    |-- wp tu ρ (Sasm code volatile ins outs clobbers) Q.
  Proof.
    intros _ _ _. rewrite wp_unseal.
    iIntros "_" (tu' Hsub) "_". iIntros (K Φ) "_". by iApply mwp_loop.
  Qed.

  Definition asm_movable (code : PrimString.string)
      (sig : list (ident * decltype)) (clobbers : list ident) : Prop := True.

  Definition asm_fun_spec (code : PrimString.string)
      (outs ins : list (ident * decltype)) (clobbers : list ident)
      (R : list (option val) -> list val -> list val -> Prop) : mpred :=
    [| asm_movable code (outs ++ ins) clobbers |] ** [| asm_results outs ins R |] **
    □ Forall ovs olds ivs ics,
        asm_operands asm_old outs ovs olds -* asm_operands asm_input ins ivs ics -*
        wp_asm code (outs ++ ins) clobbers (ovs ++ ivs)
          (Exists news, [| R olds (snd <$> ics) news |] **
             asm_operands asm_new outs ovs news ** asm_operands asm_input ins ivs ics).

  Definition wp_asm_fun (code : PrimString.string)
      (outs ins : list (ident * decltype)) (clobbers : list ident)
      (vs : list val) (Q : epred) : mpred :=
    Exists R ovs olds ivs ics,
      [| vs = ovs ++ ivs |] ** asm_fun_spec code outs ins clobbers R **
      asm_operands asm_old outs ovs olds ** asm_operands asm_input ins ivs ics **
      (Forall news, [| R olds (snd <$> ics) news |] -*
         asm_operands asm_new outs ovs news -* asm_operands asm_input ins ivs ics -* Q).

  Lemma wp_asm_nonvolatile tu ρ code volatile ins outs clobbers (Q : Kpred) :
    asm_operands_pure outs ins = true ->
    asm_outputs_stable outs clobbers = true ->
    |> (letI* vs, free :=
          seqs (List.map (fun op => wp_asm_operand tu ρ op.2) (outs ++ ins)) in
        wp_asm_fun code (asm_signature outs) (asm_signature ins) clobbers vs
          (interp tu free (Q Normal)))
    |-- wp tu ρ (Sasm code volatile ins outs clobbers) Q.
  Proof.
    intros _ _. rewrite wp_unseal.
    iIntros "_" (tu' Hsub) "_". iIntros (K Φ) "_". by iApply mwp_loop.
  Qed.
End with_cpp.

End asm_sound_F.
