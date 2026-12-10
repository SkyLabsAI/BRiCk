(*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)
Require Import skylabs.prelude.base.
Require Import skylabs.iris.extra.proofmode.proofmode.
Require Import skylabs.lang.cpp.syntax.
Require Import skylabs.lang.cpp.syntax.supported.
Require Import skylabs.lang.cpp.semantics.
Require Import skylabs.lang.cpp.notations.
Require Import skylabs.lang.cpp.code_notations.
Require Import skylabs.lang.cpp.logic.
Require Import skylabs.lang.cpp.parser.
Require Import skylabs.lang.cpp.parser.plugin.cpp2v.

#[check_types]
cpp.prog source flags "-std=c++20 --target=x86_64-linux-gnu" prog cpp:{{
using u64x4 = unsigned long __attribute__((vector_size(32)));

u64x4 vec_xor(u64x4 a, u64x4 b) { return a ^ b; }
u64x4 vec_not(u64x4 a) { return ~a; }
u64x4 vec_shl1(u64x4 a) { return a << 1; }
u64x4 vec_shr1(u64x4 a) { return a >> 1; }
u64x4 vec_xor_scalar(u64x4 a) { return a ^ 7UL; }
void vec_xor_assign(u64x4 &a, u64x4 b) { a ^= b; }
}}.

(** Genuine Clang [ext_vector_type] splat MUST NOT be normalized to [Tvector]:
    the [CK_VectorSplat] normalization in [PrintExpr.cpp] is restricted to the
    immediate RHS of a GNU vector shift/shift-assign operator. *)
cpp.prog ext_vec_splat_source flags "-std=c++20 --target=x86_64-linux-gnu" prog cpp:{{
typedef int i32x4_ext __attribute__((__ext_vector_type__(4)));
i32x4_ext ext_shl(i32x4_ext a) { return a << 1; }
}}.

(** Vector logical [&&] and [||] and vector-condition [?:] are NOT scalar
    short-circuit operations: [cpp2v] lowers them to [Eunsupported] and
    [supported.check] rejects them. *)
cpp.prog vec_land_source flags "-std=c++20 --target=x86_64-linux-gnu" prog cpp:{{
using u32x4 = unsigned int __attribute__((vector_size(16)));
using i32x4 = int __attribute__((vector_size(16)));
i32x4 vec_land(u32x4 a, u32x4 b) { return a && b; }
}}.

cpp.prog vec_lor_source flags "-std=c++20 --target=x86_64-linux-gnu" prog cpp:{{
using u32x4 = unsigned int __attribute__((vector_size(16)));
using i32x4 = int __attribute__((vector_size(16)));
i32x4 vec_lor(u32x4 a, u32x4 b) { return a || b; }
}}.

cpp.prog vec_cond_source flags "-std=c++20 --target=x86_64-linux-gnu" prog cpp:{{
using u32x4 = unsigned int __attribute__((vector_size(16)));
using i32x4 = int __attribute__((vector_size(16)));
u32x4 vec_cond(i32x4 c, u32x4 a, u32x4 b) { return c ? a : b; }
}}.

Section tests.
  Context `{Σ : cpp_logic} {σ : genv} {Hmod : source ⊧ σ}.
  #[local] Open Scope cQp_scope.

  Notation Vu64x4 := (Tvector Tulong 4).
  Notation Vi32x4 := (Tvector Tint 4).
  Notation Vf32x4 := (Tvector Tfloat 4).
  Notation Vc8x16 := (Tvector Tchar 16).

  (** Every vector function in [source] passed [cpp2v]'s [--check-types]
      (including [vec_not]'s [Ubnot] on [Tvector]) and passes [supported.check]
      with zero gaps. *)
  Example vec_ops_supported :
    check.translation_unit source = check.OK.
  Proof. vm_compute. reflexivity. Qed.

  (** Genuine [ext_vector_type] shift is rejected by [supported.check] (its
      type stays [Tunsupported], not silently normalized to [Tvector]). *)
  Example ext_vec_splat_not_supported :
    check.translation_unit ext_vec_splat_source <> check.OK.
  Proof. vm_compute. discriminate. Qed.

  (** Negative [supported.check] regressions: vector ops/casts without
      implemented semantics are rejected rather than reported [OK]. *)
  Example support_rejects_signed_vector_shift :
    check.expr (Ebinop Bshl (Evar "a"%pstring Vi32x4) (Evar "b"%pstring Vi32x4) Vi32x4) <> check.OK.
  Proof. vm_compute. discriminate. Qed.

  Example support_rejects_vector_add :
    check.expr (Ebinop Badd (Evar "a"%pstring Vu64x4) (Evar "b"%pstring Vu64x4) Vu64x4) <> check.OK.
  Proof. vm_compute. discriminate. Qed.

  Example support_rejects_float_vector_bnot :
    check.expr (Eunop Ubnot (Evar "a"%pstring Vf32x4) Vf32x4) <> check.OK.
  Proof. vm_compute. discriminate. Qed.

  Example support_rejects_float_vector_splat :
    check.expr (Ecast (Cvector_splat Vf32x4) (Evar "x"%pstring Tfloat)) <> check.OK.
  Proof. vm_compute. discriminate. Qed.

  Example support_rejects_char_vector_splat :
    check.expr (Ecast (Cvector_splat Vc8x16) (Evar "c"%pstring Tchar)) <> check.OK.
  Proof. vm_compute. discriminate. Qed.

  Example support_rejects_vector_preinc :
    check.expr (Epreinc (Evar "a"%pstring Vu64x4) Vu64x4) <> check.OK.
  Proof. vm_compute. discriminate. Qed.

  Notation Vu32x4 := (Tvector Tuint 4).

  Definition returns_unsupported (tu : translation_unit) (fn : name) : bool :=
    match tu.(symbols) !! fn with
    | Some (Ofunction f) =>
        match f.(f_body) with
        | Some (Impl (Sseq (Sreturn (Some (Eunsupported _ _)) :: nil))) => true
        | _ => false
        end
    | _ => false
    end.

  Example vec_land_lowers_to_unsupported :
    returns_unsupported vec_land_source
      (Nglobal (Nfunction function_qualifiers.N "vec_land" [Vu32x4; Vu32x4])) = true.
  Proof. vm_compute. reflexivity. Qed.

  Example vec_lor_lowers_to_unsupported :
    returns_unsupported vec_lor_source
      (Nglobal (Nfunction function_qualifiers.N "vec_lor" [Vu32x4; Vu32x4])) = true.
  Proof. vm_compute. reflexivity. Qed.

  Example vec_cond_lowers_to_unsupported :
    returns_unsupported vec_cond_source
      (Nglobal (Nfunction function_qualifiers.N "vec_cond" [Vi32x4; Vu32x4; Vu32x4])) = true.
  Proof. vm_compute. reflexivity. Qed.

  Example vec_land_not_supported :
    check.translation_unit vec_land_source <> check.OK.
  Proof. vm_compute. discriminate. Qed.

  Example vec_lor_not_supported :
    check.translation_unit vec_lor_source <> check.OK.
  Proof. vm_compute. discriminate. Qed.

  Example vec_cond_not_supported :
    check.translation_unit vec_cond_source <> check.OK.
  Proof. vm_compute. discriminate. Qed.

  Example support_rejects_vector_seqand :
    check.expr (Eseqand (Evar "a"%pstring Vu64x4) (Evar "b"%pstring Vu64x4)) <> check.OK.
  Proof. vm_compute. discriminate. Qed.

  Example support_rejects_vector_seqor :
    check.expr (Eseqor (Evar "a"%pstring Vu64x4) (Evar "b"%pstring Vu64x4)) <> check.OK.
  Proof. vm_compute. discriminate. Qed.

  Example support_rejects_vector_cond :
    check.expr (Eif (Evar "c"%pstring Vi32x4) (Evar "a"%pstring Vu64x4) (Evar "b"%pstring Vu64x4) Vu64x4) <> check.OK.
  Proof. vm_compute. discriminate. Qed.

  Example vec_convert_type_op_xor tu :
    convert_type_op tu Bxor Vu64x4 Vu64x4 = Some (Vu64x4, Vu64x4, Vu64x4) := eq_refl.

  Example vec_convert_type_op_shl tu :
    convert_type_op tu Bshl Vu64x4 Vi32x4 = Some (Vu64x4, Vi32x4, Vu64x4) := eq_refl.

  Example vec_convert_id tu (bs : list N) :
    has_type_prop (σ:=σ) (Vvec bs) Vu64x4 ->
    convert tu Vu64x4 Vu64x4 (Vvec bs) (Vvec bs).
  Proof.
    intros Hty. rewrite /convert /=. repeat split; assumption.
  Qed.

  Example vec_xor_eval tu (a b : list N) :
    has_type_prop (σ:=σ) (Vvec a) Vu64x4 ->
    has_type_prop (σ:=σ) (Vvec b) Vu64x4 ->
    eval_binop_pure tu Bxor Vu64x4 Vu64x4 Vu64x4 (Vvec a) (Vvec b)
      (Vvec (zip_with N.lxor a b)).
  Proof.
    intros Ha Hb. exact: (eval_vector_xor tu int_rank.Ilong Unsigned 4 a b Ha Hb).
  Qed.

  Example vec_bnot_eval tu (a : list N) :
    has_type_prop (σ:=σ) (Vvec a) Vu64x4 ->
    eval_unop tu Ubnot Vu64x4 Vu64x4 (Vvec a)
      (Vvec ((fun b => N.lxor b 255%N) <$> a)).
  Proof.
    intros Ha. exact: (eval_vector_bnot tu int_rank.Ilong Unsigned 4 a Ha).
  Qed.

  (** Live translated [vec_not(u64x4 a) { return ~a; }] expression verifies
      end-to-end against [eval_vector_bnot]. *)
  Example wp_vec_not_expr (ρ : region) (a : list N) (Q : val -> epred) :
    _local ρ "a" |-> primR Vu64x4 1$m (Vvec a) **
    (_local ρ "a" |-> primR Vu64x4 1$m (Vvec a) -*
     Q (Vvec ((fun b => N.lxor b 255%N) <$> a)))
    |-- wp_operand source ρ
          (Eunop Ubnot (Ecast Cl2r (Evar "a" Vu64x4)) Vu64x4)
          (fun r free => interp source free (Q r)).
  Proof.
    iIntros "(Ha & HQ)".
    iDestruct (observe [| has_type_prop (σ:=σ) (Vvec a) Vu64x4 |] with "Ha") as %Hty.
    iApply wp_operand_unop.
    iApply wp_operand_cast_l2r_prim. rewrite /wp_glval /=.
    iApply wp_lval_var. rewrite /read_decl /=.
    iDestruct (observe (reference_to Vu64x4 (_local ρ "a")) with "Ha") as "#Hra".
    iSplitR; first by iExact "Hra".
    iExists (Vvec a). iSplit; first by (iExists 1$m; iFrame "Ha").
    iExists (Vvec ((fun b => N.lxor b 255%N) <$> a)).
    iSplit.
    - iPureIntro. exact: (eval_vector_bnot source int_rank.Ilong Unsigned 4 a Hty).
    - rewrite -interp_intro_id. iApply ("HQ" with "Ha").
  Qed.

  (** End-to-end body WP proof for translated [vec_not(u64x4 a) { return ~a; }]
      looked up directly in [source.(symbols)], connecting the translated
      function body to [eval_vector_bnot]. *)
  Example wp_vec_not_from_source (ρ : region) (a : list N) (Q : Kpred) :
    exists f body,
      source.(symbols) !!
        Nglobal (Nfunction function_qualifiers.N "vec_not" [Vu64x4]) =
        Some (Ofunction f) /\
      f.(f_body) = Some (Impl body) /\
      (get_return_type ρ = f.(f_return) ->
       _local ρ "a" |-> primR Vu64x4 1$m (Vvec a) **
       (Forall p : ptr,
          _local ρ "a" |-> primR Vu64x4 1$m (Vvec a) -*
          p |-> tptsto_fuzzyR Vu64x4 1$m (Vvec ((fun b => N.lxor b 255%N) <$> a)) -*
          |> Q (ReturnVal p))
       |-- wp source ρ body Q).
  Proof.
    eexists _, _. split; [reflexivity | split; [reflexivity |]].
    intros Hrty.
    iIntros "(Ha & HQ)".
    iApply wp_seq. rewrite wp_block_unfold /wp_block_head /=.
    iModIntro. iModIntro. iModIntro.
    rewrite /Kblock /Kblock_inner /Klabels /=. iApply wp_return. rewrite Hrty /=.
    iIntros (p).
    iApply (wp_initialize_intro_val _ _ Vu64x4 p); [done | done |].
    iApply (wp_operand_frame _ _ _ _ _
              (fun r fs => interp source fs (p |-> tptsto_fuzzyR Vu64x4 1$m r -* |> Q (ReturnVal p)))
              with "[] [Ha HQ]"); [done | |].
    - iIntros (r fs) "Hfs Hp".
      iApply (interp_frame with "[Hp] Hfs").
      iIntros "HK". cbn.
      iDestruct ("HK" with "Hp") as "HQ".
      iNext. by iModIntro.
    - iApply (wp_vec_not_expr ρ a
                (fun r => p |-> tptsto_fuzzyR Vu64x4 1$m r -* |> Q (ReturnVal p))).
      iFrame "Ha".
      iIntros "Ha Hp".
      iApply ("HQ" with "Ha Hp").
  Qed.
End tests.
