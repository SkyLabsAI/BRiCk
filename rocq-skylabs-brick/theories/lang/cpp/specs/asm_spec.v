(*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)

(** * Specifications of assembly blocks *)

Require Import skylabs.iris.extra.proofmode.proofmode.

Require Import skylabs.lang.cpp.syntax.
Require Import skylabs.lang.cpp.semantics.
Require Import skylabs.lang.cpp.logic.pred.
Require Import skylabs.lang.cpp.logic.asm.
Require Import skylabs.lang.cpp.specs.cpp_specs.

Section with_resolver.
  Context `{Σ : cpp_logic} {σ : genv}.

  (** [asm_spec code sig clobbers PQ]: the volatile assembly blocks with this
      code, operand signature ([asm_signature]) and clobbers satisfy [PQ]. The
      signature and the arguments of [PQ] have the order of the numbers in the
      code: first the outputs, then the inputs. The argument for an operand of a
      reference type is the pointer to the object. The result of [PQ] is
      ignored. For example,
      <<asm volatile("movl %1, %0" : "=r"(r) : "r"(x))>> for two <<int>>
      variables:
<<
      asm_spec "movl %1, %0" [("=r", Tref Tint); ("r", Tint)] []
        (\arg{r} "%0" (Vptr r)
         \arg{x} "%1" (Vint x)
         \pre r |-> anyR Tint 1$m
         \post r |-> intR 1$m x)
>>
      Nothing proves an [asm_spec]: it is an assumption about the compiled code
      (see [logic/asm.v]). *)
  Definition asm_spec (code : PrimString.string) (sig : list (ident * decltype))
      (clobbers : list ident) (PQ : WpSpec_cpp_val) : mpred :=
    □ Forall (vs : list val) (Q : mpred),
      PQ vs (fun _ => Q) -* wp_asm code sig clobbers vs Q.

  #[global] Instance asm_spec_persistent : Persistent4 asm_spec.
  Proof. rewrite /asm_spec. apply _. Qed.
  #[global] Instance asm_spec_affine : Affine4 asm_spec.
  Proof. rewrite /asm_spec. apply _. Qed.

  Lemma wp_asm_spec code sig clobbers PQ vs (Q : mpred) :
    asm_spec code sig clobbers PQ |--
      PQ vs (fun _ => Q) -* wp_asm code sig clobbers vs Q.
  Proof. iIntros "#spec PQ". by iApply "spec". Qed.
End with_resolver.
#[global] Hint Opaque asm_spec : typeclass_instances.
