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

Module Type aux_sound_F (Import Mem : OPSEM_MEM) (Import Env : OPSEM_ENV Mem).
Import Env.WPE Env.const Env.builtins Env.cptr Env.destroy Env.initializers Env.call Env.func Env.atomics Env.E Env.S Env.E__newdelete Env.E__bitfield.

#[local] Set Printing Coercions.

(** ** Lifting lemmas for the objects of class type *)

Section lifting.
  Context {thread_info : biIndex} {Σ : gFunctors} {CL : cpp_logic thread_info Σ}.
  Context {σ : genv} {MM : MachineMem} {SI : StateInterp σ}.

  Lemma mwp_alloc_obj c ty k Φ :
    plan σ c = Aalloc_obj ty k ->
    ▷ (∀ p, WPm (k p) Φ) ⊢ WPm c Φ.
  Proof.
    iIntros (Hp) "H". iLöb as "IH". iApply mwp_lift; first by rewrite Hp.
    iIntros (m) "Hm". iApply fupd_mask_intro; first set_solver. iIntros "Hclose".
    iSplit. { iPureIntro. exists c, m. rewrite /mstep Hp /=. by right. }
    iIntros "!>" (c1 m'). rewrite /mstep Hp /=.
    iIntros ([[p [Ha ->]]|[-> ->]]); iMod "Hclose" as "_".
    - iMod (mem_interp_alloc_obj with "Hm") as "$"; first done.
      iModIntro. by iApply "H".
    - iModIntro. iFrame "Hm". by iApply "IH".
  Qed.

  Lemma mwp_claim_obj c ty p c' Φ :
    plan σ c = Aclaim_obj ty p c' ->
    ▷ (type_ptr ty p -∗ _at p (tblockR ty (cQp.mut 1)) -∗ WPm c' Φ) ⊢ WPm c Φ.
  Proof.
    iIntros (Hp) "H". iLöb as "IH". iApply mwp_lift; first by rewrite Hp.
    iIntros (m) "Hm". iApply fupd_mask_intro; first set_solver. iIntros "Hclose".
    iSplit. { iPureIntro. exists c, m. rewrite /mstep Hp /=. by right. }
    iIntros "!>" (c1 m'). rewrite /mstep Hp /=.
    iIntros ([[Ha ->]|[-> ->]]); iMod "Hclose" as "_".
    - iMod (mem_interp_claim_obj with "Hm") as "($ & T & B)"; first done.
      iModIntro. by iApply ("H" with "T B").
    - iModIntro. iFrame "Hm". by iApply "IH".
  Qed.

  Lemma mwp_check_obj c ty p c' Φ :
    plan σ c = Acheck_obj ty p c' ->
    ▷ (type_ptr ty p -∗ WPm c' Φ) ⊢ WPm c Φ.
  Proof.
    iIntros (Hp) "H". iLöb as "IH". iApply mwp_lift; first by rewrite Hp.
    iIntros (m) "Hm". iApply fupd_mask_intro; first set_solver. iIntros "Hclose".
    iSplit. { iPureIntro. exists c, m. rewrite /mstep Hp /=. by right. }
    iIntros "!>" (c1 m'). rewrite /mstep Hp /=.
    iIntros ([[[m1 Ha] [-> ->]]|[-> ->]]); iMod "Hclose" as "_".
    - iDestruct (mem_interp_check_obj with "Hm") as "[$ T]"; first done.
      iModIntro. by iApply ("H" with "T").
    - iModIntro. iFrame "Hm". by iApply "IH".
  Qed.

  (** An identity change ([Aident], [mem_interp_identity]). At [IOinit] the
      machine can loop, as at [Aclaim_obj]. At [IOrevert] and [IOsettle] the
      step exists ([mem_interp_identity_exists]). *)
  Lemma mwp_ident c op cls p c' Φ :
    plan σ c = Aident op cls p c' ->
    ident_pre (genv_tu σ) op cls p -∗
    ▷ (ident_post (genv_tu σ) op cls p -∗ WPm c' Φ) -∗ WPm c Φ.
  Proof.
    iIntros (Hp) "P H".
    destruct op as [| |]; last 2 first.
    1,2: iApply mwp_lift; first by rewrite Hp.
    1,2: iIntros (m) "Hm";
         iDestruct (mem_interp_identity_exists with "Hm P") as %[m1 Hm1]; first done.
    1,2: iApply fupd_mask_intro; first set_solver; iIntros "Hclose".
    1,2: iSplit; first by iPureIntro; exists c', m1; rewrite /mstep Hp /=.
    1,2: iIntros "!>" (c1 m'); rewrite /mstep Hp /=.
    1,2: iIntros ([Ha ->]); iMod "Hclose" as "_".
    1,2: iMod (mem_interp_identity _ _ _ _ _ Ha with "Hm P") as "[$ Q]".
    1,2: iModIntro; by iApply ("H" with "Q").
    iLöb as "IH". iApply mwp_lift; first by rewrite Hp.
    iIntros (m) "Hm". iApply fupd_mask_intro; first set_solver. iIntros "Hclose".
    iSplit. { iPureIntro. exists c, m. rewrite /mstep Hp /=. by right. }
    iIntros "!>" (c1 m'). rewrite /mstep Hp /=.
    iIntros ([[Ha ->]|[-> ->]]); iMod "Hclose" as "_".
    - iMod (mem_interp_identity _ _ _ _ _ Ha with "Hm P") as "[$ Q]".
      iModIntro. by iApply ("H" with "Q").
    - iModIntro. iFrame "Hm". by iApply ("IH" with "P H").
  Qed.

  Lemma mwp_free_obj c ty p c' Φ :
    plan σ c = Afree_obj ty p c' ->
    _at p (tblockR ty (cQp.mut 1)) -∗ ▷ WPm c' Φ -∗ WPm c Φ.
  Proof.
    iIntros (Hp) "Hp H". iApply mwp_lift; first by rewrite Hp.
    iIntros (m) "Hm".
    iDestruct (mem_interp_free_obj with "Hm Hp") as "[%Hred Hfree]".
    iApply fupd_mask_intro; first set_solver. iIntros "Hclose".
    iSplit. { iPureIntro. destruct Hred as [m' ?]. exists c', m'. by rewrite /mstep Hp. }
    iIntros "!>" (c1 m'). rewrite /mstep Hp /=. iIntros ([Hs ->]).
    iMod "Hclose" as "_". iMod ("Hfree" $! m' with "[//]") as "$".
    iModIntro. done.
  Qed.

  Lemma mwp_open_struct c cls st flds p c' Φ :
    plan σ c = Aopen_struct cls p c' ->
    (genv_tu σ).(types) !! cls = Some (Gstruct st) -> struct_fields st = Some flds ->
    _at p (tblockR (Tnamed cls) (cQp.mut 1)) -∗
    ▷ (p |-> structR cls (cQp.mut 1) -∗
       ([∗ list] f ∈ flds, fld_opened σ cls p f) -∗
       ([∗ list] b ∈ st.(s_bases), type_ptr (Tnamed b.1) (p ,, o_base σ cls b.1)) -∗
       WPm c' Φ) -∗
    WPm c Φ.
  Proof.
    iIntros (Hp Hcls Hst) "Hp H". iApply mwp_lift; first by rewrite Hp.
    iIntros (m) "Hm".
    iDestruct (mem_interp_open_struct with "Hm Hp") as "[%Hred Hopen]"; [done..|].
    iApply fupd_mask_intro; first set_solver. iIntros "Hclose".
    iSplit. { iPureIntro. destruct Hred as [m' ?]. exists c', m'. by rewrite /mstep Hp. }
    iIntros "!>" (c1 m'). rewrite /mstep Hp /=. iIntros ([Hs ->]).
    iMod "Hclose" as "_". iMod ("Hopen" $! m' with "[//]") as "($ & S & F & B)".
    iModIntro. iApply ("H" with "S F B").
  Qed.

  Lemma mwp_close_struct c cls st flds p c' Φ :
    plan σ c = Aclose_struct cls p c' ->
    (genv_tu σ).(types) !! cls = Some (Gstruct st) -> struct_fields st = Some flds ->
    p |-> structR cls (cQp.mut 1) -∗
    ([∗ list] f ∈ flds, fld_closed σ cls p f) -∗
    ([∗ list] b ∈ st.(s_bases), _at (p ,, o_base σ cls b.1) (tblockR (Tnamed b.1) (cQp.mut 1))) -∗
    ▷ (_at p (tblockR (Tnamed cls) (cQp.mut 1)) -∗ WPm c' Φ) -∗
    WPm c Φ.
  Proof.
    iIntros (Hp Hcls Hst) "S F B H". iApply mwp_lift; first by rewrite Hp.
    iIntros (m) "Hm".
    iDestruct (mem_interp_close_struct with "Hm S F B") as "[%Hred Hcl]"; [done..|].
    iApply fupd_mask_intro; first set_solver. iIntros "Hclose".
    iSplit. { iPureIntro. destruct Hred as [m' ?]. exists c', m'. by rewrite /mstep Hp. }
    iIntros "!>" (c1 m'). rewrite /mstep Hp /=. iIntros ([Hs ->]).
    iMod "Hclose" as "_". iMod ("Hcl" $! m' with "[//]") as "($ & B)".
    iModIntro. iApply ("H" with "B").
  Qed.
End lifting.

Section with_cpp.
  Context {thread_info : biIndex} {Σ : gFunctors} {CL : cpp_logic thread_info Σ}.
  Context {σ : genv}.


  (** The destruction of a scalar object ([destroy_val]) gives back the full
      ownership of the object at the type that the machine frees. *)
  Lemma destroy_val_scalar tu qty p ty c Q :
    scalar_type qty = Some (ty, c) ->
    destroy_val tu qty p Q ⊢ |={⊤}=> (∃ v, p |-> tptstoR ty (cQp.mk c 1) v) ∗ Q.
  Proof.
    rewrite /scalar_type destroy_val_decompose_type.
    destruct (decompose_type qty) as [cv rty]; simpl.
    destruct (q_volatile cv) => //.
    destruct rty => //= -[<- <-];
      rewrite wp_destroy_val_unfold /= wp_destroy_prim_elim;
      done.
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

  (** The name of the destructor does not change in a larger unit. *)
  Lemma class_dtor_sub_module tu tu' cls dn :
    sub_module tu tu' -> class_dtor tu cls = Some dn -> class_dtor tu' cls = Some dn.
  Proof.
    rewrite /class_dtor => Hsub.
    destruct (tu.(types) !! cls) as [[]|] eqn:Hcls => // -[<-].
    - by rewrite (sub_module_preserves_gunion _ _ _ _ Hsub Hcls).
    - by rewrite (sub_module_preserves_gstruct _ _ _ _ Hsub Hcls).
    - by rewrite (sub_module_preserves_gopaque _ _ _ _ Hsub Hcls).
  Qed.

  Lemma plan_free_class tu x qty p K cv cls :
    decompose_type qty = (cv, Tnamed cls) ->
    plan σ (Ffree tu (FreeTemps.delete x qty p), K) = plan_destroy σ tu qty p K.
  Proof.
    move=> Hd. have Hs : scalar_type qty = None.
    { rewrite /scalar_type Hd /=. by destruct (q_volatile cv). }
    rewrite /= Hs. destruct qty => //; by simpl in Hd.
  Qed.

  (** The destruction of an object of class type ([destroy_val],
      [wp_destroy_named], [wp_destructor]): the call of the destructor, then
      the deallocation of the storage ([tblockR]) and of the result object
      of the call. *)
  Lemma destroy_class_sound tu tu' x qty p cv cls Q K Φ :
    sub_module tu tu' -> decompose_type qty = (cv, Tnamed cls) ->
    destroy_val tu qty p Q -∗
    (Q -∗ WPm (Fret Rdone, K) Φ) -∗
    WPm (Ffree tu' (FreeTemps.delete x qty p), K) Φ.
  Proof.
    iIntros (Hsub Hd) "H HK".
    have Hp := plan_free_class tu' x qty p K cv cls Hd.
    rewrite destroy_val_decompose_type Hd /= wp_destroy_val_unfold /=.
    destruct (q_const cv) eqn:Hc.
    { iApply mwp_loop. by rewrite Hp /plan_destroy Hd Hc. }
    destruct (class_dtor tu' cls) as [dn|] eqn:Hdt; last first.
    { iApply mwp_loop. by rewrite Hp /plan_destroy Hd Hc Hdt. }
    iMod "H". iApply mwp_tau; first by rewrite Hp /plan_destroy Hd Hc Hdt.
    iNext. rewrite wp_destroy_named_unfold /=.
    have Hdn : forall dn', class_dtor tu cls = Some dn' -> dn' = dn.
    { move=> dn' /(class_dtor_sub_module _ _ _ _ Hsub). rewrite Hdt. by case. }
    repeat case_match; try by iMod "H"; iDestruct (ERROR_elim with "H") as "[]".
    (* a class with virtual bases has no [class_dtor]: the machine looped *)
    all: try match goal with
      | Hv : types _ !! _ = Some (Gvstruct _) |- _ =>
          by exfalso; move: Hdt;
          rewrite /class_dtor (sub_module_preserves_gvstruct _ _ _ _ Hsub Hv)
      end.
    all: rewrite (Hdn _ ltac:(by rewrite /class_dtor H)).
    all: rewrite wp_destructor_unfold /= /wp_mfptr wp_fptr_unseal.
    all: iApply (wp_fptr_m_elim with "H").
    all: iIntros (r) "(%v & R & B & Q)".
    all: iApply (mwp_free_obj with "B"); first done.
    all: iNext; rewrite _at_primR _at_tptsto_fuzzyR /=.
    all: iDestruct "R" as "(_ & _ & %v' & _ & R)".
    all: iApply (mwp_free with "R"); first done.
    all: iNext; by iApply "HK".
  Qed.

  Lemma interp_sound_aux tu tu' free Q K Φ :
    sub_module tu tu' ->
    interp tu free Q -∗
    (Q -∗ WPm (Fret Rdone, K) Φ) -∗
    WPm (Ffree tu' free, K) Φ.
  Proof.
    move=> Hsub.
    move: Q K. induction free as [|x qty p|qty p|va p|ty p q|f IHf g IHg|f IHf g IHg] => Q K;
      iIntros "H HK"; rewrite interp_unfold /=.
    - wp_tau. iMod "H". by iApply "HK".
    - destruct (scalar_type qty) as [[ty c]|] eqn:Hs.
      + iMod (destroy_val_scalar with "H") as "[[%v Hp] Q]"; first done.
        iApply (mwp_free with "Hp"); first by rewrite /= Hs.
        iNext. by iApply "HK".
      + destruct (decompose_type qty) as [cv t0] eqn:Hd.
        assert ((exists cls, t0 = Tnamed cls) \/ plan_destroy σ tu' qty p K = Aloop)
          as [[cls ->]|Hloop].
        { rewrite /plan_destroy Hd. destruct t0; eauto. }
        { by iApply (destroy_class_sound with "H HK"). }
        destruct (ref_type qty) as [[t rv]|] eqn:Hr.
        { (* A reference: the machine frees its storage. *)
          destruct qty => //.
          all: rewrite destroy_val_wp_destroy_val wp_destroy_val_unfold /= wp_destroy_prim_elim.
          all: iMod "H" as "[[%v Hp] Q]".
          all: iApply (mwp_free with "Hp"); first done.
          all: iNext; by iApply "HK". }
        (* An array of scalars. *)
        destruct qty; try by rewrite /= in Hr.
        all: try (iApply mwp_loop; by rewrite /= ?Hs ?Hloop).
        rename qty into ety.
        destruct (scalar_type ety) as [[ty c]|] eqn:He; last by iApply mwp_loop; rewrite /= ?Hs He.
        rewrite destroy_val_wp_destroy_val wp_destroy_val_unfold /=.
        iMod "H". iApply mwp_tau; first by rewrite /= ?Hs He. iNext.
        by iApply (destroy_array_sound with "H HK").
    - (* [delete_arg] is not modelled. *) by iApply mwp_loop.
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
  Proof. iIntros (Hsub) "_". by iApply interp_sound_aux. Qed.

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

  (** The initialization of an object of class type ([wp_initialize] and
      [Finitialize]): the machine runs [wp_init]. The machine claims the
      storage during the initialization; the result is a valid reference. *)
  Lemma initialize_class_sound tu tu' ρ qty cv cls p e Q K Φ :
    sub_module tu tu' -> decompose_type qty = (cv, Tnamed cls) ->
    denoteModule tu' -∗ wp_initialize tu ρ qty p e Q -∗
    (∀ free, reference_to qty p -∗ Q free -∗ WPm (Fret (Rtemps free), K) Φ) -∗
    WPm (Finitialize tu' ρ qty p e, K) Φ.
  Proof.
    iIntros (Hsub Hd) "#M H HK".
    have Hs : scalar_type qty = None.
    { rewrite /scalar_type Hd. by destruct (q_volatile cv). }
    have Ha : array_scalar qty = None by destruct qty.
    have Hq := decompose_type_equiv qty.
    rewrite /wp_initialize qual_norm_decompose_type Hd /=.
    destruct (q_volatile cv) eqn:Hv.
    { by iApply mwp_loop; rewrite /= /plan_initialize Hs Ha Hd Hv. }
    iApply mwp_tau; first by rewrite /= /plan_initialize Hs Ha Hd Hv. iNext.
    rewrite (wp_initialize_unqualified_elim_aggregate _ _ _ _ qty); [|by rewrite -Hq Hd|done].
    rewrite wp_init_unseal.
    iSpecialize ("H" $! tu' with "[//] M"). iSpecialize ("H" $! qty with "[//]").
    iApply "H". iIntros (free) "#R Q". iApply ("HK" with "[] Q"). by iApply "R".
  Qed.

  (** The initialization of an object ([wp_initialize] and [Finitialize]).
      The machine allocates the object before the initialization. Thus, the
      lemma takes the ownership of the uninitialized object. *)
  Lemma initialize_sound tu tu' ρ qty p e Q K Φ :
    sub_module tu tu' ->
    denoteModule tu' -∗ wp_initialize tu ρ qty p e Q -∗
    (∀ ty c, [| scalar_type qty = Some (ty, c) |] -∗ p |-> tptstoR ty (cQp.mut 1) Vundef) -∗
    (∀ free, Q free -∗ WPm (Fret (Rtemps free), K) Φ) -∗
    WPm (Finitialize tu' ρ qty p e, K) Φ.
  Proof.
    iIntros (Hsub) "#M H Hp HK".
    destruct (scalar_type qty) as [[ty c]|] eqn:Hs; last first.
    { (* An array of scalars ([array_scalar]): the machine runs [wp_init]. *)
      destruct (array_scalar qty) as [[[ety0 c] sz]|] eqn:Ha.
      2:{ (* A class type: the machine runs [wp_init]. *)
        rewrite /wp_initialize qual_norm_decompose_type.
        have Hq := decompose_type_equiv qty.
        destruct (decompose_type qty) as [cv t] eqn:Hd.
        destruct t; try by iApply mwp_loop; rewrite /= /plan_initialize Hs Ha Hd.
        destruct (q_volatile cv) eqn:Hv.
        { by iApply mwp_loop; rewrite /= /plan_initialize Hs Ha Hd Hv. }
        iApply mwp_tau; first by rewrite /= /plan_initialize Hs Ha Hd Hv. iNext.
        rewrite (wp_initialize_unqualified_elim_aggregate _ _ _ _ qty); [|by rewrite -Hq|done].
        rewrite wp_init_unseal.
        iSpecialize ("H" $! tu' with "[//] M"). iSpecialize ("H" $! qty with "[//]").
        iApply "H". iIntros (free) "_ Q". by iApply "HK". }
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
         rewrite _at_tptsto_fuzzyR; iExists v;  by iFrame ]).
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
    default_initialize tu qty p Q -∗ p |-> tptstoR ty (cQp.mut 1) Vundef -∗
    |={⊤}=> Q FreeTemps.id.
  Proof.
    move: ty. induction qty => ty Hs; iIntros "H Hp"; rewrite default_initialize_unfold.
    all: try (by move: Hs; rewrite /scalar_type).
    all: try (move: Hs; rewrite /scalar_type /= => Hs; injection Hs as <-; simpl;
      iApply ("H" with "[Hp]"); rewrite uninitR_tptstoR; iExact "Hp").
    - (* member pointers: the logic has no default initialization *)
      iMod "H". iDestruct (ERROR_elim with "H") as "[]".
    - have [Hv Hc] := scalar_type_some _ _ _ Hs.
      move: Hs Hv Hc. rewrite /scalar_type decompose_type_qual /=.
      destruct (decompose_type qty) as [cv rty] eqn:Hd; simpl.
      destruct q, cv => //= Hs _ _.
      iApply (IHqty with "H Hp"). by rewrite /scalar_type Hd.
  Qed.
End with_cpp.

End aux_sound_F.
