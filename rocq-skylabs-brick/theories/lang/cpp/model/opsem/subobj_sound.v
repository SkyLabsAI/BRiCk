(*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)

(** * Soundness for class subobjects

The machine supports the fields of class type of a class of
[struct_fields].

- Construction: [Aopen_struct] keeps the storage of each class field as a
  kept block ([fld_opened]). The initializer of the field claims it
  ([Aclaim_obj]), as for a local object.
- Destruction ([wpd_members], [Fdmembers]): the machine destroys the fields,
  the last field first. The destruction of a scalar field is logical. For a
  class field, the machine calls its destructor; the destructor gives back
  the storage of the field ([wp_destructor]), and [Aclose_struct] takes it
  ([fld_closed]).
- Bases: as class fields. A base is initialized before the identity of the
  object, and destroyed after it ([bases_sound], [dbases_sound]).
- Identity changes: [wp_unsettle_identity] is a ghost update
  ([unsettle_sound]). [wp_init_identity], [wp_revert_identity] and
  [wp_settle_identity] are steps of the machine ([Aident], [ident_sound]):
  they write the dynamic type that virtual calls read.
- Casts of glvalues to a base or a derived class: an offset step.

This file has the lemmas that the proofs of [ctor_sound.v] use. *)

Require Import skylabs.iris.extra.proofmode.proofmode.
Require Import skylabs.iris.extra.bi.errors.

Require Import skylabs.lang.cpp.logic.
Require Import skylabs.lang.cpp.logic.dispatch.
Require Import skylabs.lang.cpp.model.opsem.sound_base.
Require Import skylabs.lang.cpp.model.opsem.aux_sound.

Module Type subobj_sound_F (Import Mem : OPSEM_MEM) (Import Env : OPSEM_ENV Mem)
    (Import aux_sound : aux_sound_F Mem Env).
Import Env.WPE Env.const Env.builtins Env.cptr Env.destroy Env.initializers Env.call Env.func Env.atomics Env.E Env.S Env.E__newdelete Env.E__bitfield.

#[local] Set Printing Coercions.

(** The fields of a class of [struct_fields]. *)
Notation FIELDS fields :=
  (mapM (fun m => pair m.(mem_name) <$> fld_of m) fields) (only parsing).

Lemma fld_of_inv m k :
  fld_of m = Some k ->
  (exists ty c, scalar_type m.(mem_type) = Some (ty, c) /\ k = FKscalar ty) \/
  (exists cls, scalar_type m.(mem_type) = None /\ m.(mem_type) = Tnamed cls /\ k = FKclass cls).
Proof.
  rewrite /fld_of. destruct (scalar_type _) as [[ty c]|] eqn:Hs.
  - move=> [<-]. left. by eauto.
  - destruct (mem_type m) => // -[<-]. right. by eauto.
Qed.

Lemma struct_fields_inv st flds :
  struct_fields st = Some flds -> FIELDS st.(s_fields) = Some flds.
Proof.
  rewrite /struct_fields.
  destruct (bool_decide (0 < s_size st)%N) => //=.
  destruct (bool_decide (NoDup (mem_name <$> _))) => //=.
  by destruct (bool_decide (NoDup (fst <$> _))).
Qed.

(** The items of a constructor: the bases, the identity, then the fields. *)
Lemma ctor_items_inv inits st items :
  ctor_items inits st = Some items ->
  exists bitems fitems,
    mapM (fun b => IIbase b.1 <$> base_init inits b.1) st.(s_bases) = Some bitems /\
    mapM (fun m => IIfield m.(mem_type) m.(mem_name) <$> member_init inits m) st.(s_fields)
      = Some fitems /\
    items = bitems ++ IIident :: fitems.
Proof.
  rewrite /ctor_items.
  destruct (mapM _ st.(s_bases)) as [bs|] => //=.
  destruct (mapM _ st.(s_fields)) as [fs|] => //= -[<-].
  by eauto.
Qed.

(** ** Unsettled identities *)

Section forget.
  Context {thread_info : biIndex} {Σ : gFunctors} {CL : cpp_logic thread_info Σ} {σ : genv}.

  (** A settled token becomes unsettled without a step ([derivationR_forget]). *)
  Lemma deriv_forget cls path (p : ptr) :
    p |-> derivationR cls path (cQp.mut 1) ⊢ |={⊤}=> p |-> derivationR cls nil (cQp.mut 1).
  Proof.
    iIntros "D". iApply fupd_mask_mono; last first.
    { rewrite -_at_fupd. by rewrite derivationR_forget. }
    set_solver.
  Qed.

  Lemma derivs_forget tu f ib cls path path' (p : ptr) :
    p |-> identity.derivationsR' tu (cQp.mut 1) true f ib cls path
    ⊢ |={⊤}=> p |-> identity.derivationsR' tu (cQp.mut 1) false f ib cls path'.
  Proof.
    elim: f ib cls path path' p => [|f IH] ib cls path path' p /=; first by iIntros "$".
    destruct (types tu !! cls) as [[]|]; try by iIntros "$".
    (* a [Gstruct] and a [Gvstruct]: the same two parts *)
    all: rewrite !_at_sep !_at_big_sepL; iIntros "[D Bs]"; iSplitL "D";
      [ case_match; [by iApply deriv_forget|by rewrite !_at_emp]
      | iApply big_sepL_fupd; iApply (big_sepL_mono with "Bs");
        intros k b _; rewrite !_at_offsetR; by iApply IH ].
  Qed.

  (** [wp_unsettle_identity] needs no step. *)
  Lemma unsettle_sound tu b (p : ptr) :
    p |-> derivationsR tu true b [b] (cQp.mut 1) ⊢ |={⊤}=> p |-> unsettledR tu true b (cQp.mut 1).
  Proof. rewrite /derivationsR /unsettledR. apply derivs_forget. Qed.

End forget.

Section with_cpp.
  Context {thread_info : biIndex} {Σ : gFunctors} {CL : cpp_logic thread_info Σ}.
  Context {σ : genv}.


  (** The destruction of a class field ([destroy_val], [wp_destroy_named],
      [wp_destructor]): the call of the destructor, then the deallocation
      of the result. The storage of the field ([tblockR]) goes to the
      continuation. *)
  Lemma dmember_class_sound tu cls (p : ptr) (o : offset) c l Q K Φ :
    sub_module tu (genv_tu σ) ->
    destroy_val tu (Tnamed c) (p ,, o) Q -∗
    (_at (p ,, o) (tblockR (Tnamed c) (cQp.mut 1)) -∗ Q -∗
       WPm (Fdmembers cls p l, K) Φ) -∗
    WPm (Fdmembers cls p (DIsub o (FKclass c) :: l), K) Φ.
  Proof.
    iIntros (Hsub) "H HK".
    rewrite destroy_val_decompose_type /= wp_destroy_val_unfold /=.
    destruct (class_dtor (genv_tu σ) c) as [dn|] eqn:Hdt; last first.
    { iApply mwp_loop. by rewrite /= Hdt. }
    iMod "H". iApply mwp_tau; first by rewrite /= Hdt.
    iNext. rewrite wp_destroy_named_unfold /=.
    have Hdn : forall dn', class_dtor tu c = Some dn' -> dn' = dn.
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
    all: rewrite _at_primR _at_tptsto_fuzzyR /=.
    all: iDestruct "R" as "(_ & _ & %v' & _ & R)".
    all: iApply (mwp_free with "R"); first done.
    all: iNext; by iApply ("HK" with "B Q").
  Qed.

  (** The destruction of the fields ([wpd_members] and [Fdmembers]), the
      last field first. [acc] is the destruction of the fields before
      [fields]; [l] are the fields that the machine destroys after them. *)
  Lemma dmembers_sound tu cls (p : ptr) fields flds acc l R K Φ :
    sub_module tu (genv_tu σ) ->
    FIELDS fields = Some flds ->
    interp tu (foldl (fun a b => FreeTemps.seq b a) acc
      (map (fun m => FreeTemps.delete None m.(mem_type) (p ,, _field (Field cls m.(mem_name))))
         fields)) R -∗
    (([∗ list] f ∈ flds, fld_closed σ cls p f) -∗ interp tu acc R -∗
       WPm (Fdmembers cls p l, K) Φ) -∗
    WPm (Fdmembers cls p (((fun f => DIsub (o_field σ (Field cls f.1)) f.2) <$> rev flds) ++ l), K) Φ.
  Proof.
    move=> Hsub. elim: fields flds acc l => [|m fs IH] flds acc l /=.
    - move=> [<-] /=. iIntros "H HK". by iApply ("HK" with "[] H").
    - destruct (fld_of m) as [k|] eqn:Hk => //=.
      destruct (mapM _ fs) as [fl'|] eqn:Hfs => //= -[<-].
      iIntros "H HK". rewrite /= fmap_app -app_assoc /=.
      iApply (IH with "H"); first done.
      iIntros "F H".
      iEval (rewrite (interp_unfold (FreeTemps.seq _ _)) /=
                     (interp_unfold (FreeTemps.delete _ _ _)) /=) in "H".
      destruct (fld_of_inv _ _ Hk) as [(ty & c & Hs & ->)|(c0 & Hs & Hm & ->)].
      + iMod (destroy_val_scalar with "H") as "[[%v Hp] H]"; first done.
        wp_tau. iApply ("HK" with "[Hp F] H"). iFrame "F". by iExists c, v.
      + rewrite Hm. iApply (dmember_class_sound with "H"); first done.
        iIntros "B H". iApply ("HK" with "[B F] H"). by iFrame.
  Qed.
  (** ** Identity changes *)

  (** An identity change in a translation unit [tu] of the program
      ([mwp_ident]): [derivationsR_ok] and [unsettledR_ok] change the
      translation unit of the tokens. *)
  Lemma ident_sound tu op cls (p : ptr) c c' R Φ :
    sub_module tu (genv_tu σ) -> plan σ c = Aident op cls p c' ->
    ident_pre tu op cls p -∗ (ident_post tu op cls p -∗ R) -∗
    (R -∗ WPm c' Φ) -∗ WPm c Φ.
  Proof.
    iIntros (Hsub Hp) "P H HK".
    iAssert (ident_pre (genv_tu σ) op cls p ∗
             [| supports_with_fuel tu cls (NM.cardinal (genv_tu σ).(types)) |])%I
      with "[P]" as "[P %Hs]".
    { destruct op; rewrite /ident_pre.
      - by iApply (unsettledR_ok tu (genv_tu σ) Hsub with "P").
      - by iApply (derivationsR_ok tu (genv_tu σ) Hsub with "P").
      - by iApply (unsettledR_ok tu (genv_tu σ) Hsub with "P"). }
    iApply (mwp_ident with "P"); first done.
    iIntros "!> Q". iApply "HK". iApply "H".
    destruct op; rewrite /ident_post.
    - by rewrite (derivationsR_ok_supports tu (genv_tu σ) Hsub cls Hs).
    - by rewrite (unsettledR_ok_supports tu (genv_tu σ) Hsub cls Hs).
    - by rewrite (derivationsR_ok_supports tu (genv_tu σ) Hsub cls Hs).
  Qed.

  (** The statement of the axiom [ax] of BRiCk. *)
  #[local] Notation RULE ax :=
    ltac:(let T := type of (ax thread_info Σ CL σ) in exact T) (only parsing).

  (** ** Casts of glvalues to a base or a derived class *)

  (** The step of [plan_glcast]: the operand as a glvalue, then the
      offset. The rule gives [reference_to] of the result, thus the check
      [mem_ref] of the step holds ([mem_interp_ref]). *)
  Lemma glcast_sound tu tu' ρ (e : Expr) (ty : type) (E : Expr) vc (off : offset)
      (Q : ptr -> FreeTemps -> epred) K Φ :
    sub_module tu tu' ->
    plan σ (Feval vc tu' ρ E, K) = plan_glcast tu' ρ ty (Some off) e K ->
    ty_eq (type_of E) ty ->
    denoteModule tu' -∗
    wp_glval tu ρ e (fun addr free => reference_to ty (addr ,, off) ** Q (addr ,, off) free) -∗
    (∀ p free, reference_to (type_of E) p -∗ Q p free -∗ WPm (Fret (Rloc p free), K) Φ) -∗
    WPm (Feval vc tu' ρ E, K) Φ.
  Proof.
    iIntros (Hsub Hp Hty) "#M H HK". rewrite /wp_glval wp_lval_unseal wp_xval_unseal.
    destruct (valcat_of e) eqn:Hvc.
    2: by iApply mwp_loop; rewrite Hp /plan_glcast /glval_cat Hvc.
    all: iApply mwp_tau; first by rewrite Hp /plan_glcast /glval_cat Hvc.
    all: iNext; iApply ("H" $! tu' with "[//] M"); iIntros (p free) "_ [#R Q]".
    all: iApply mwp_mem; first done.
    all: iSplit; first by iIntros (m) "Hm"; iDestruct (mem_interp_ref with "Hm R") as %Hr;
           iPureIntro; split; [by split|]; move=> c' [_ ->].
    all: iNext; iApply ("HK" with "[R] Q").
    all: by iApply (reference_to_ty_eq with "R").
  Qed.

  Lemma wp_lval_cast_derived2base : RULE (@E_rules.wp_lval_cast_derived2base).
  Proof.
    intros tu ρ e ty path Q. rewrite wp_lval_unseal.
    iIntros "H" (tu' Hsub) "#M". iIntros (K Φ) "HK".
    destruct (static_ok VCl (Ecast (Cderived2base path (Tref ty)) e)) eqn:Hok;
      last by iApply mwp_loop; rewrite /= Hok.
    have Hty : ty_eq (type_of (Ecast (Cderived2base path (Tref ty)) e)) ty by apply Is_true_true.
    destruct (drop_qualifiers (type_of e)) eqn:Hd; try by iExFalso; iExact "H".
    destruct (drop_qualifiers ty) eqn:Hb; try by iExFalso; iExact "H".
    destruct (derived_to_base_ty _ _) as [off|] eqn:Hoff; last by iExFalso; iExact "H".
    iApply (glcast_sound with "M H HK"); [done| |done].
    by rewrite /= Hok /plan_derived2base Hd Hb Hoff.
  Qed.

  Lemma wp_xval_cast_derived2base : RULE (@E_rules.wp_xval_cast_derived2base).
  Proof.
    intros tu ρ e ty path Q. rewrite wp_xval_unseal.
    iIntros "H" (tu' Hsub) "#M". iIntros (K Φ) "HK".
    destruct (static_ok VCx (Ecast (Cderived2base path (Trv_ref ty)) e)) eqn:Hok;
      last by iApply mwp_loop; rewrite /= Hok.
    have Hty : ty_eq (type_of (Ecast (Cderived2base path (Trv_ref ty)) e)) ty by apply Is_true_true.
    destruct (drop_qualifiers (type_of e)) eqn:Hd; try by iExFalso; iExact "H".
    destruct (drop_qualifiers ty) eqn:Hb; try by iExFalso; iExact "H".
    destruct (derived_to_base_ty _ _) as [off|] eqn:Hoff; last by iExFalso; iExact "H".
    iApply (glcast_sound with "M H HK"); [done| |done].
    by rewrite /= Hok /plan_derived2base Hd Hb Hoff.
  Qed.

  Lemma wp_lval_cast_base2derived : RULE (@E_rules.wp_lval_cast_base2derived).
  Proof.
    intros tu ρ e ty path Q. rewrite wp_lval_unseal.
    iIntros "H" (tu' Hsub) "#M". iIntros (K Φ) "HK".
    destruct (static_ok VCl (Ecast (Cbase2derived path (Tref ty)) e)) eqn:Hok;
      last by iApply mwp_loop; rewrite /= Hok.
    have Hty : ty_eq (type_of (Ecast (Cbase2derived path (Tref ty)) e)) ty by apply Is_true_true.
    destruct (drop_qualifiers (type_of e)) eqn:Hd; try by iExFalso; iExact "H".
    destruct (drop_qualifiers ty) eqn:Hb; try by iExFalso; iExact "H".
    destruct (base_to_derived_ty _ _) as [off|] eqn:Hoff; last by iExFalso; iExact "H".
    iApply (glcast_sound with "M H HK"); [done| |done].
    by rewrite /= Hok /plan_base2derived Hd Hb Hoff.
  Qed.

  Lemma wp_xval_cast_base2derived : RULE (@E_rules.wp_xval_cast_base2derived).
  Proof.
    intros tu ρ e ty path Q. rewrite wp_xval_unseal.
    iIntros "H" (tu' Hsub) "#M". iIntros (K Φ) "HK".
    destruct (static_ok VCx (Ecast (Cbase2derived path (Trv_ref ty)) e)) eqn:Hok;
      last by iApply mwp_loop; rewrite /= Hok.
    have Hty : ty_eq (type_of (Ecast (Cbase2derived path (Trv_ref ty)) e)) ty by apply Is_true_true.
    destruct (drop_qualifiers (type_of e)) eqn:Hd; try by iExFalso; iExact "H".
    destruct (drop_qualifiers ty) eqn:Hb; try by iExFalso; iExact "H".
    destruct (base_to_derived_ty _ _) as [off|] eqn:Hoff; last by iExFalso; iExact "H".
    iApply (glcast_sound with "M H HK"); [done| |done].
    by rewrite /= Hok /plan_base2derived Hd Hb Hoff.
  Qed.
  (** ** Bases *)

  (** The initialization of the bases ([wpi_bases] and [Finits]): the
      initialization of each base subobject, then the identity change
      ([wp_unsettle_identity], no step), then the temporaries. *)
  Lemma bases_sound tu tu' ρ cls (thisp : ptr) inits (bases : list (globname * LayoutInfo))
      bitems fitems Q K Φ :
    sub_module tu tu' ->
    mapM (fun b => IIbase b.1 <$> base_init inits b.1) bases = Some bitems ->
    denoteModule tu' -∗
    wpi_bases tu ρ cls thisp inits (List.map fst bases) Q -∗
    (Q -∗ WPm (Finits tu' ρ cls thisp fitems, K) Φ) -∗
    WPm (Finits tu' ρ cls thisp (bitems ++ fitems), K) Φ.
  Proof.
    move=> Hsub. elim: bases bitems Q => [|b bs IH] bitems Q /=.
    - move=> [<-] /=. iIntros "#M H HK". by iApply "HK".
    - destruct (base_init inits b.1) as [e|] eqn:Hbi => //=.
      destruct (mapM _ bs) as [bits|] eqn:Hbits => //= -[<-] /=.
      move: Hbi. rewrite /base_init.
      destruct (List.filter _ inits) as [|i [|i' is']] eqn:Hfl => // -[He].
      rewrite He.
      iIntros "#M H HK". wp_tau.
      iApply (initialize_sound with "M H []"); first done.
      { iIntros (ty' c' Hs). by inversion Hs. }
      iIntros (free) "H". rewrite /wp_unsettle_identity.
      iDestruct "H" as "[D H]".
      iMod (unsettle_sound with "D") as "D".
      iDestruct ("H" with "D") as "H".
      wp_tau. iApply (interp_sound with "M H"); first done.
      iIntros "H". wp_tau.
      iApply (IH bits _ eq_refl with "M H HK").
  Qed.

  (** The items of the destruction of the bases ([dtor_items]). *)
  Notation DBASES cls bases :=
    (mjoin ((fun b => [DIsettle b.1; DIsub (o_base σ cls b.1) (FKclass b.1)]) <$> rev bases))
    (only parsing).

  (** The destruction of the bases ([wpd_bases] and [Fdmembers]), the last
      base first: the identity change ([wp_settle_identity], [Aident]), then
      the call of the destructor of the base. The storage of each base goes
      to the continuation. *)
  Lemma dbases_sound tu cls (p : ptr) (bases : list (globname * LayoutInfo)) R l K Φ :
    sub_module tu (genv_tu σ) ->
    wpd_bases tu cls p (List.map fst bases) R -∗
    (([∗ list] b ∈ bases, _at (p ,, o_base σ cls b.1) (tblockR (Tnamed b.1) (cQp.mut 1))) -∗ R -∗
       WPm (Fdmembers cls p l, K) Φ) -∗
    WPm (Fdmembers cls p (DBASES cls bases ++ l), K) Φ.
  Proof.
    move=> Hsub. elim: bases R l => [|b bs IH] R l /=.
    - iIntros "H HK". by iApply ("HK" with "[] H").
    - iIntros "H HK". rewrite fmap_app join_app -app_assoc /=.
      iApply (IH with "H").
      iIntros "Bs W". rewrite /wpd_base /wp_settle_identity.
      iDestruct "W" as "[U W]".
      iApply (ident_sound tu IOsettle with "U W"); [done|done|].
      iIntros "W". iEval (rewrite interp_unfold /=) in "W".
      iApply (dmember_class_sound with "W"); first done.
      iIntros "B R". iApply ("HK" with "[B Bs] R"). by iFrame.
  Qed.

  Lemma dbases_sound_nil tu cls (p : ptr) (bases : list (globname * LayoutInfo)) R K Φ :
    sub_module tu (genv_tu σ) ->
    wpd_bases tu cls p (List.map fst bases) R -∗
    (([∗ list] b ∈ bases, _at (p ,, o_base σ cls b.1) (tblockR (Tnamed b.1) (cQp.mut 1))) -∗ R -∗
       WPm (Fdmembers cls p nil, K) Φ) -∗
    WPm (Fdmembers cls p (DBASES cls bases), K) Φ.
  Proof.
    iIntros (Hsub) "H HK".
    rewrite -(app_nil_r (DBASES cls bases)).
    by iApply (dbases_sound with "H HK").
  Qed.
End with_cpp.

End subobj_sound_F.
