(*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)

(** Smoke test for [skylabs.lang.cpp.asm_interop]: lifting an in-place
    [extern "C"] assembly byte-buffer contract [void f(uint8_t* dst,
    const uint8_t* src, const uint8_t* dst_in)] (with [dst == dst_in] aliasing,
    modeled on Monad's [monad_vm_runtime_mul]) into BRiCk's [cptrR]. *)

Require Import skylabs.prelude.base.
Require Import skylabs.iris.extra.proofmode.proofmode.
Require Import skylabs.lang.cpp.syntax.
Require Import skylabs.lang.cpp.semantics.
Require Import skylabs.lang.cpp.logic.
Require Import skylabs.lang.cpp.asm_interop.

Set Default Proof Using "Type*".

Section asm_interop_test.
  Context `{Σ : cpp_logic} {σ : genv}.

  Definition xor32_bytes (xs ys : list N) : list N :=
    (fun '(x, y) => N.lxor x y) <$> zip xs ys.

  Lemma xor32_bytes_length xs ys :
    length xs = 32%nat -> length ys = 32%nat ->
    length (xor32_bytes xs ys) = 32%nat.
  Proof.
    intros Hx Hy. unfold xor32_bytes.
    rewrite length_fmap length_zip Hx Hy. reflexivity.
  Qed.

  Definition inplace_xor32_contract : AsmByteContract := {|
    asm_c_args := [Tptr Tuchar; Tptr (Tconst Tuchar); Tptr (Tconst Tuchar)];
    asm_c_ret  := Tvoid;
    asm_c_pre  := fun args ro rw =>
      exists (ap bp : ptr) (a_bs b_bs : list N),
        args = [AsmValPtr bp; AsmValPtr ap; AsmValPtr bp] /\
        ro = [(ap, a_bs)] /\
        rw = [(bp, b_bs)] /\
        length a_bs = 32%nat /\
        length b_bs = 32%nat;
    asm_c_post := fun args ro rw rw' rv =>
      rv = AsmRetVoid /\
      forall ap bp a_bs b_bs,
        args = [AsmValPtr bp; AsmValPtr ap; AsmValPtr bp] ->
        ro = [(ap, a_bs)] ->
        rw = [(bp, b_bs)] ->
        rw' = [(bp, xor32_bytes a_bs b_bs)];
  |}.

  Definition inplace_xor32_fspec : function_spec := {|
    fs_cc := CC_C;
    fs_arity := Ar_Definite;
    fs_return := Tvoid;
    fs_arguments := [Tptr Tuchar; Tptr (Tconst Tuchar); Tptr (Tconst Tuchar)];
    fs_spec := fun ls Q =>
      Exists (pv0 pv1 pv2 ap bp : ptr) (qa : cQp.t) (a_bs b_bs : list N),
        [| ls = [pv0; pv1; pv2] /\
           length a_bs = 32%nat /\ length b_bs = 32%nat /\
           asm_bytes_wf a_bs /\ asm_bytes_wf b_bs |] **
        pv0 |-> tptsto_fuzzyR (Tptr Tuchar) 1$m (Vptr bp) **
        pv1 |-> tptsto_fuzzyR (Tptr Tuchar) 1$m (Vptr ap) **
        pv2 |-> tptsto_fuzzyR (Tptr Tuchar) 1$m (Vptr bp) **
        ap |-> rawsR qa (raw_int_byte <$> a_bs) **
        bp |-> rawsR 1$m (raw_int_byte <$> b_bs) **
        (Forall pr : ptr,
           pv0 |-> anyR (Tptr Tuchar) 1$m -*
           pv1 |-> anyR (Tptr Tuchar) 1$m -*
           pv2 |-> anyR (Tptr Tuchar) 1$m -*
           ap |-> rawsR qa (raw_int_byte <$> a_bs) -*
           bp |-> rawsR 1$m (raw_int_byte <$> xor32_bytes a_bs b_bs) -*
           pr |-> primR Tvoid 1$m Vvoid -*
           Q pr);
  |}.

  Example inplace_xor32_cptrR (p : ptr) :
    asm_code_at inplace_xor32_contract p |-- p |-> cptrR inplace_xor32_fspec.
  Proof.
    iApply (asm_code_at_cptrR inplace_xor32_contract inplace_xor32_fspec p eq_refl).
    iIntros "!>" (ls Q) "Hpre".
    iDestruct "Hpre" as (pv0 pv1 pv2 ap bp qa a_bs b_bs)
      "((-> & %Hla & %Hlb & %Hwfa & %Hwfb) & Hpv0 & Hpv1 & Hpv2 & Ha & Hb & HK)".
    iExists [AsmValPtr bp; AsmValPtr ap; AsmValPtr bp],
            [(qa, (ap, a_bs))],
            [(bp, b_bs)].
    iSplitR. { iPureIntro. repeat constructor. }
    iSplitR. { iPureIntro. reflexivity. }
    iSplitR. { iPureIntro. constructor; [exact Hwfa | constructor]. }
    iSplitR. { iPureIntro. constructor; [exact Hwfb | constructor]. }
    iSplitR. { iPureIntro. exists ap, bp, a_bs, b_bs. repeat split; assumption. }
    iSplitL "Hpv0 Hpv1 Hpv2". { rewrite /asm_arg_slotsR /to_heap_type /=. iFrame. }
    iSplitL "Ha". { rewrite /asm_sliceR /=. iFrame. }
    iSplitL "Hb". { rewrite /asm_sliceR /=. iFrame. }
    iIntros (rw' rv pr Hrv _ [-> Hpost]) "Hslots (Ha & _) Hrw' Hpr".
    iEval (rewrite /asm_arg_slots_anyR /to_heap_type /=) in "Hslots".
    iEval (rewrite /asm_ret_slotR /to_heap_type /=) in "Hpr".
    iDestruct "Hslots" as "(Hpv0 & Hpv1 & Hpv2 & _)".
    specialize (Hpost ap bp a_bs b_bs eq_refl eq_refl eq_refl).
    subst rw'. cbn.
    iDestruct "Hrw'" as "[Hb _]".
    iApply ("HK" with "Hpv0 Hpv1 Hpv2 Ha Hb Hpr").
  Qed.

End asm_interop_test.
