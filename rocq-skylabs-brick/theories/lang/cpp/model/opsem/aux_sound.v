(*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)

(** * Soundness of the derived computations of BRiCk

BRiCk defines [interp] (the destruction of temporaries), [wp_discard] and
[wp_initialize] from the weakest preconditions. The machine has a focus for
each of them. The lemmas of this file connect the two. *)

Require Import skylabs.iris.extra.proofmode.proofmode.
Require Import skylabs.iris.extra.bi.errors.

Require Import skylabs.lang.cpp.logic.
Require Import skylabs.lang.cpp.model.opsem.sound_base.

#[local] Set Printing Coercions.

Section with_cpp.
  Context {thread_info : biIndex} {Σ : gFunctors} {CL : cpp_logic thread_info Σ}.
  Context {σ : genv} {MM : MachineMem} {SI : StateInterp σ}.
  Context {MD : MachineDet} {OM : OperatorMono} {WM : WpModel}.

  #[local] Set Default Proof Using "WM".

  (** The destruction of a scalar object ([destroy_val]) gives back the full
      ownership of the object at the type that the machine frees. *)
  Lemma destroy_val_scalar tu qty p ty c Q :
    scalar_type qty = Some (ty, c) ->
    destroy_val tu qty p Q ⊢ |={⊤}=> (∃ v, tptsto ty (cQp.mk c 1) p v) ∗ Q.
  Proof.
    rewrite /scalar_type destroy_val_decompose_type.
    destruct (decompose_type qty) as [cv rty]; simpl.
    destruct (q_volatile cv) => //.
    destruct rty => //= -[<- <-];
      rewrite wp_destroy_val_unfold /= wp_destroy_prim_elim;
      by setoid_rewrite _at_tptstoR.
  Qed.

  (** The destruction of the elements of an array of scalars
      ([wp_destroy_array] and [arr_frees]), the last element first. *)
  Lemma destroy_array_sound tu tu' ety n p ty c Q K Φ :
    scalar_type ety = Some (ty, c) ->
    wp_destroy_array tu QM ety n p Q -∗
    (Q -∗ WPm (Fret Rdone, K) Φ) -∗
    WPm (Ffree tu' (arr_frees σ ety n p), K) Φ.
  Proof.
    move=> Hs. move: Q K. induction n as [|n IH] using N.peano_ind => Q K; iIntros "H HK".
    - rewrite wp_destroy_array_0 /arr_frees seqN_0 /=. wp_tau. iMod "H". by iApply "HK".
    - rewrite wp_destroy_array_succ /arr_frees seqN_S_end_app foldl_app /= -/(arr_frees σ ety n p).
      rewrite -destroy_val_wp_destroy_val.
      iMod (destroy_val_scalar with "H") as "[[%v Hp] H]"; first done.
      wp_tau. iApply (mwp_free with "Hp"); first by rewrite /= Hs.
      iNext. wp_tau. by iApply (IH with "H HK").
  Qed.

  Lemma interp_sound_aux tu tu' free Q K Φ :
    interp tu free Q -∗
    (Q -∗ WPm (Fret Rdone, K) Φ) -∗
    WPm (Ffree tu' free, K) Φ.
  Proof.
    move: Q K. induction free as [|x qty p|va p|ty p q|f IHf g IHg|f IHf g IHg] => Q K;
      iIntros "H HK"; rewrite interp_unfold /=.
    - wp_tau. iMod "H". by iApply "HK".
    - destruct (scalar_type qty) as [[ty c]|] eqn:Hs.
      + iMod (destroy_val_scalar with "H") as "[[%v Hp] Q]"; first done.
        iApply (mwp_free with "Hp"); first by rewrite /= Hs.
        iNext. by iApply "HK".
      + (* An array of scalars. *)
        destruct qty; try (iApply mwp_loop; by rewrite /= ?Hs).
        rename qty into ety.
        destruct (scalar_type ety) as [[ty c]|] eqn:He; last by iApply mwp_loop; rewrite /= ?Hs He.
        rewrite destroy_val_wp_destroy_val wp_destroy_val_unfold /=.
        iMod "H". iApply mwp_tau; first by rewrite /= ?Hs He. iNext.
        by iApply (destroy_array_sound with "H HK").
    - by iApply mwp_loop.
    - by iApply mwp_loop.
    - wp_tau. iApply (IHf with "H"). iIntros "H". wp_tau.
      iApply (IHg with "H HK").
    - iMod "H" as (Qf Qg) "(Hf & Hg & HQ)".
      iApply mwp_choice; first done. iNext. iSplit.
      + wp_tau. iApply (IHf with "Hf"). iIntros "Qf". wp_tau.
        iApply (IHg with "Hg"). iIntros "Qg". iMod ("HQ" with "Qf Qg") as "Q".
        by iApply "HK".
      + wp_tau. iApply (IHg with "Hg"). iIntros "Qg". wp_tau.
        iApply (IHf with "Hf"). iIntros "Qf". iMod ("HQ" with "Qf Qg") as "Q".
        by iApply "HK".
  Qed.

  (** The destruction of temporaries ([interp] and [Ffree]). *)
  Lemma interp_sound tu tu' free Q K Φ :
    sub_module tu tu' ->
    denoteModule tu' -∗ interp tu free Q -∗
    (Q -∗ WPm (Fret Rdone, K) Φ) -∗
    WPm (Ffree tu' free, K) Φ.
  Proof. iIntros (_) "_". iApply interp_sound_aux. Qed.

  (** The evaluation of a discarded expression ([wp_discard] and
      [Fdiscard]). *)
  Lemma discard_sound tu tu' ρ e Q K Φ :
    sub_module tu tu' ->
    denoteModule tu' -∗ wp_discard tu ρ e Q -∗
    (∀ free, Q free -∗ WPm (Fret (Rtemps free), K) Φ) -∗
    WPm (Fdiscard tu' ρ e, K) Φ.
  Proof.
    iIntros (Hsub) "#M H HK". rewrite /wp_discard.
    destruct (valcat_of e) eqn:Hvc.
    - destruct (is_bf_glvalue e) eqn:Hbf; first by iApply mwp_loop; rewrite /= /plan_discard Hvc Hbf.
      rewrite wp_lval_unseal. iApply mwp_tau; first by rewrite /= /plan_discard Hvc Hbf. iNext.
      iApply ("H" $! tu' with "[//] M"). iIntros (p free) "_ Q".
      wp_tau. by iApply "HK".
    - destruct (is_value_type (type_of e)) eqn:Hv; last by iApply mwp_loop; rewrite /= /plan_discard Hvc Hv.
      rewrite wp_operand_unseal. iApply mwp_tau; first by rewrite /= /plan_discard Hvc Hv. iNext.
      iApply ("H" $! tu' with "[//] M"). iIntros (v free) "_ Q". iIntros (w _).
      wp_tau. by iApply "HK".
    - destruct (is_bf_glvalue e) eqn:Hbf; first by iApply mwp_loop; rewrite /= /plan_discard Hvc Hbf.
      rewrite wp_xval_unseal. iApply mwp_tau; first by rewrite /= /plan_discard Hvc Hbf. iNext.
      iApply ("H" $! tu' with "[//] M"). iIntros (p free) "_ Q".
      wp_tau. by iApply "HK".
  Qed.

  (** The initialization of an object ([wp_initialize] and [Finitialize]).
      The machine allocates the object before the initialization. Thus, the
      lemma takes the ownership of the uninitialized object. *)
  Lemma initialize_sound tu tu' ρ qty p e Q K Φ :
    sub_module tu tu' ->
    denoteModule tu' -∗ wp_initialize tu ρ qty p e Q -∗
    (∀ ty c, [| scalar_type qty = Some (ty, c) |] -∗ tptsto ty (cQp.mut 1) p Vundef) -∗
    (∀ free, Q free -∗ WPm (Fret (Rtemps free), K) Φ) -∗
    WPm (Finitialize tu' ρ qty p e, K) Φ.
  Proof.
    iIntros (Hsub) "#M H Hp HK".
    destruct (scalar_type qty) as [[ty c]|] eqn:Hs; last first.
    { (* An array of scalars ([array_scalar]): the machine runs [wp_init]. *)
      destruct (array_scalar qty) as [[[ety0 c] sz]|] eqn:Ha;
        last by iApply mwp_loop; rewrite /= /plan_initialize Hs Ha.
      iApply mwp_tau; first by rewrite /= /plan_initialize Hs Ha. iNext.
      move: Ha. destruct qty => //= Ha.
      destruct (scalar_type qty) as [[??]|] => //. case_bool_decide as Hsz => //.
      rewrite /wp_initialize.
      change (qual_norm (wp_initialize_unqualified tu ρ) (Tarray qty n))
        with (wp_initialize_unqualified tu ρ QM (Tarray qty n)).
      rewrite wp_initialize_unqualified_elim /= bool_decide_true // wp_init_unseal.
      iApply ("H" $! tu' with "[//] M [//]"). iIntros (free) "_ Q". by iApply "HK". }
    destruct (bool_decide (erase_qualifiers (type_of e) = ty)) eqn:Hty;
      last by iApply mwp_loop; rewrite /= /plan_initialize Hs Hty.
    apply bool_decide_eq_true in Hty.
    iSpecialize ("Hp" $! ty c with "[//]").
    iApply mwp_tau; first by rewrite /= /plan_initialize Hs bool_decide_true. iNext.
    rewrite /wp_initialize qual_norm_decompose_type.
    move: Hs. rewrite /scalar_type.
    destruct (decompose_type qty) as [cv rty]; simpl.
    rewrite wp_initialize_unqualified_elim.
    destruct (q_volatile cv) => //.
    rewrite wp_operand_unseal.
    destruct rty => //= -[Hty' Hc]; rewrite Hty' Hc;
      iApply ("H" $! tu' with "[//] M"); iIntros (v free) "#T Q"; iIntros (w Hw);
      (iApply (mwp_store _ _ _ _ _ _ _ v with "[] Hp");
       [done
       | rewrite -Hty; by apply (proj1 (val_related_erase _ _ _))
       | rewrite -Hty; by iApply (has_type_ty_eq with "T"); apply ty_eq_erase_l
       | iIntros "!> Hp"; iApply "HK"; iApply "Q";
         rewrite _at_tptsto_fuzzyR; iExists v; rewrite _at_tptstoR; by iFrame ]).
  Qed.

  (** The facts about the qualifiers that [scalar_type] checks. *)
  Lemma scalar_type_some qty ty c :
    scalar_type qty = Some (ty, c) ->
    q_volatile (decompose_type qty).1 = false /\ c = q_const (decompose_type qty).1.
  Proof.
    rewrite /scalar_type. destruct (decompose_type qty) as [cv rty]; simpl.
    destruct (q_volatile cv) => //. by destruct rty => // -[_ <-].
  Qed.

  (** The default initialization of a scalar object ([default_initialize]),
      for a declaration without an initializer ([wp_decl_var] and
      [plan_decl]). The machine allocates the object before. It does not
      support a <<const>> object without an initializer (it loops). *)
  Lemma default_initialize_sound tu qty p ty Q :
    scalar_type qty = Some (ty, false) ->
    default_initialize tu qty p Q -∗ tptsto ty (cQp.mut 1) p Vundef -∗
    |={⊤}=> Q FreeTemps.id.
  Proof.
    move: ty. induction qty => ty Hs; iIntros "H Hp"; rewrite default_initialize_unfold.
    all: try (by move: Hs; rewrite /scalar_type).
    all: try (move: Hs; rewrite /scalar_type /= => Hs; injection Hs as <-; simpl;
      iApply ("H" with "[Hp]"); rewrite uninitR_tptstoR _at_tptstoR; iExact "Hp").
    - (* member pointers: the logic has no default initialization *)
      iMod "H". iDestruct (ERROR_elim with "H") as "[]".
    - have [Hv Hc] := scalar_type_some _ _ _ Hs.
      move: Hs Hv Hc. rewrite /scalar_type decompose_type_qual /=.
      destruct (decompose_type qty) as [cv rty] eqn:Hd; simpl.
      destruct q, cv => //= Hs _ _.
      iApply (IHqty with "H Hp"). by rewrite /scalar_type Hd.
  Qed.
End with_cpp.
