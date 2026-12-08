(*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)

(** * Soundness of the rules for objects of class type

The machine supports the objects of the classes of [struct_scalars]: a
<<struct>> of positive size, without bases and without virtual functions,
whose fields have scalar types.

- The caller side: [wp_init_constructor]. The machine gives the storage of
  the object ([Aclaim_obj], the law [mem_interp_claim_obj]), evaluates the
  arguments, then calls the constructor.
- The callee side: [ctor_at_ok] and [dtor_at_ok] of [compile.v]. At the
  start of a constructor, the storage becomes the padding and the
  uninitialized fields ([Aopen_struct]). At the end of a destructor, the
  padding and the fields become the storage again ([Aclose_struct]).
- The destruction at the end of the scope is in [aux_sound.v]
  ([destroy_class_sound]).

The identity of an object of such a class is empty: the class has no bases
and no virtual functions ([identity_emp]). *)

Require Import skylabs.iris.extra.proofmode.proofmode.
Require Import skylabs.iris.extra.bi.errors.

Require Import skylabs.lang.cpp.logic.
Require Import skylabs.lang.cpp.compile.
Require Import skylabs.lang.cpp.model.opsem.sound_base.
Require Import skylabs.lang.cpp.model.opsem.aux_sound.
Require Import skylabs.lang.cpp.model.opsem.array_sound.
Require Import skylabs.lang.cpp.model.opsem.call_sound.
Require Import skylabs.lang.cpp.model.opsem.const_sound.
Require Import skylabs.lang.cpp.model.opsem.func_sound.

#[local] Set Printing Coercions.
#[local] Arguments type_of_value : simpl never.

(** ** Types *)

#[local] Notation DECOMP q t := (qual_norm' (fun q t => (q, t)) q t) (only parsing).

Lemma qual_norm'_named_equiv (t u : type) :
  t ≡ u -> forall q cv cls, DECOMP q t = (cv, Tnamed cls) <-> DECOMP q u = (cv, Tnamed cls).
Proof.
  induction 1; intros q0 cv cls; simpl; try done.
  all: try by rewrite right_id.
  all: try by rewrite assoc.
  all: repeat match goal with
         | IH : forall q cv cls, _ <-> _ |- _ => rewrite IH; clear IH
         end; done.
Qed.

(** The equivalent types of a class type have the same qualifiers. *)
Lemma decompose_type_named_equiv t u cv cls :
  t ≡ u -> decompose_type t = (cv, Tnamed cls) -> decompose_type u = (cv, Tnamed cls).
Proof. move=> Htu. by apply (qual_norm'_named_equiv _ _ Htu QM). Qed.

Lemma erase_qualifiers_named t cv cls :
  decompose_type t = (cv, Tnamed cls) -> erase_qualifiers t = Tnamed cls.
Proof. move=> Hd. by rewrite erase_qualifiers_decompose_type Hd. Qed.

Lemma scalar_params_of ts :
  forallb (fun t => if scalar_type t is Some _ then true else false) ts = true ->
  scalar_params ts = true.
Proof.
  elim: ts => [|t ts IH] //= /andb_prop [Ht Hts].
  rewrite /param_ok. destruct (scalar_type t) => //=. by apply IH.
Qed.

Lemma cardinal_pos {A} (m : NM.t A) k v : m !! k = Some v -> 0 < NM.cardinal m.
Proof.
  move=> Hf. rewrite NM.cardinal_1.
  apply NM.find_2, NM.elements_1 in Hf.
  destruct (NM.elements m); [inversion Hf|simpl; lia].
Qed.

(** The fields of a class of [struct_scalars]. *)
#[local] Notation FIELDS fields :=
  (mapM (fun m => match scalar_type m.(mem_type) with
                  | Some (ty, _) => Some (m.(mem_name), ty)
                  | None => None
                  end) fields) (only parsing).

Lemma struct_scalars_inv st flds :
  struct_scalars st = Some flds ->
  st.(s_bases) = nil /\ has_vtable st = false /\ FIELDS st.(s_fields) = Some flds.
Proof.
  rewrite /struct_scalars.
  destruct (bool_decide (s_bases st = [])) eqn:Hb => //=.
  destruct (has_vtable st) => //=.
  destruct (bool_decide (0 < s_size st)%N) => //= Hm.
  apply bool_decide_eq_true in Hb. done.
Qed.

Section with_cpp.
  Context {thread_info : biIndex} {Σ : gFunctors} {CL : cpp_logic thread_info Σ}.
  Context {σ : genv} {MM : MachineMem} {SI : StateInterp σ}.
  Context {MD : MachineDet} {OM : OperatorMono} {WM : WpModel}.

  #[local] Set Default Proof Using "WM".

  (** The statement of the axiom [ax] of BRiCk. *)
  #[local] Notation RULE ax :=
    ltac:(let T := type of (ax thread_info Σ CL σ) in exact T) (only parsing).

  (** ** The identity of an object of a class of [struct_scalars] *)

  Lemma identity_emp tu cls st b path q (p : ptr) :
    (genv_tu σ).(types) !! cls = Some (Gstruct st) ->
    tu.(types) !! cls = Some (Gstruct st) ->
    st.(s_bases) = nil -> has_vtable st = false ->
    ⊢ p |-> derivationsR tu b cls path q ∗ p |-> unsettledR tu b cls q.
  Proof using.
    move=> Hσ Hcls Hb Hv.
    have := cardinal_pos _ _ _ Hσ.
    rewrite /derivationsR /unsettledR.
    destruct (NM.cardinal (types (genv_tu σ))) as [|n]; first lia. move=> _ /=.
    rewrite Hcls Hb Hv andb_false_r /=.
    rewrite !_at_sep !_at_emp. by iSplit; iSplit.
  Qed.

  (** The destruction of the fields ([wpd_members]) of a class of
      [struct_scalars]: the fields have scalar types, thus the destruction
      gives back the full ownership of each field. *)
  Lemma wpd_members_scalars tu cls (p : ptr) fields flds R :
    FIELDS fields = Some flds ->
    wpd_members tu cls p fields R ⊢
    |={⊤}=> ([∗ list] f ∈ flds, ∃ c v, tptsto f.2 (cQp.mk c 1) (p ,, o_field σ (Field cls f.1)) v) ∗ R.
  Proof.
    rewrite /wpd_members /FreeTemps.seqs_rev.
    have Hgen : forall acc fields flds, FIELDS fields = Some flds ->
      interp tu (foldl (fun a b => FreeTemps.seq b a) acc
        (map (fun m => FreeTemps.delete None m.(mem_type) (p ,, _field (Field cls m.(mem_name)))) fields)) R ⊢
      |={⊤}=> ([∗ list] f ∈ flds, ∃ c v, tptsto f.2 (cQp.mk c 1) (p ,, o_field σ (Field cls f.1)) v) ∗
              interp tu acc R.
    { move=> acc0 fs. elim: fs acc0 => [|m fs IH] acc0 fl /=.
      - move=> [<-] /=. by iIntros "$".
      - destruct (scalar_type (mem_type m)) as [[ty c]|] eqn:Hs => //=.
        destruct (mapM _ fs) as [fl'|] eqn:Hfs => //= -[<-].
        iIntros "H". iMod (IH with "H") as "[F H]"; first done.
        iEval (rewrite (interp_unfold (FreeTemps.seq _ _)) /=
                       (interp_unfold (FreeTemps.delete _ _ _)) /=) in "H".
        iMod (destroy_val_scalar with "H") as "[[%v Hp] H]"; first done.
        iModIntro. iFrame "H F". iExists c, v. done. }
    move=> Hf. iIntros "H". iMod (Hgen with "H") as "[$ H]"; first done.
    iEval (rewrite interp_unfold /=) in "H". done.
  Qed.

  (** ** The caller side *)

  Lemma plan_init_ctor tu ρ ty p cnd es ety K cv cls c :
    decompose_type ty = (cv, Tnamed cls) -> q_const cv = false ->
    tu.(symbols) !! cnd = Some (Oconstructor c) ->
    plan σ (Finit tu ρ ty p (Econstructor cnd es ety), K) =
    match marg_types (type_of_value (Oconstructor c)) with
    | Some (ts, Ar_Definite) =>
        if bool_decide (length ts = length es) &&
           forallb (fun t => if scalar_type t is Some _ then true else false) ts
        then Aclaim_obj (Tnamed cls) p
               (Fargs evaluation_order.nd tu ρ
                  (map (fun '(t, e) => CIarg t e) (combine ts es)) nil
                  (CallCFin (type_of_value (Oconstructor c)) (_global cnd) p ts), K)
        else Aloop
    | _ => Aloop
    end.
  Proof using. move=> Hd Hc Hs. by rewrite /= Hd Hc Hs. Qed.

  (** The result object of a constructor ([KFrecv] of type <<void>>, then
      [KFdiscard]): the machine reads it and frees it. *)
  Lemma ctor_result_sound (r : ptr) free K Φ :
    r |-> primR Tvoid (cQp.mut 1) Vvoid -∗
    ▷ ▷ ▷ WPm (Fret (Rtemps free), K) Φ -∗
    WPm (Fret (Robj r), KFrecv VCo Tvoid free :: KFdiscard :: K) Φ.
  Proof.
    iIntros "R HK".
    rewrite _at_primR _at_tptsto_fuzzyR /=.
    iDestruct "R" as "(_ & _ & %v' & %Hv & R)". rewrite _at_tptstoR.
    iApply (mwp_load _ _ _ _ Vvoid); first done.
    iSplit.
    - iExists _, v'. by iFrame.
    - iIntros "!>" (w Hw). iApply (mwp_free with "R"); first done.
      iIntros "!>". wp_tau. done.
  Qed.

  Lemma wp_init_constructor_sound : RULE (@wp_init_constructor).
  Proof.
    intros tu ρ cls ty cv this cnd es Q Hd. rewrite wp_init_unseal.
    iIntros "H" (tu' Hsub) "#M". iIntros (ty' Hty K Φ) "HK".
    have Hd' := decompose_type_named_equiv _ _ _ _ Hty Hd.
    destruct (q_const cv) eqn:Hc; first by iApply mwp_loop; rewrite /= Hd' Hc.
    rewrite /type_of_ctor.
    destruct (symbols tu !! cnd) as [o|] eqn:Hsym;
      last by iDestruct (ERROR_elim with "H") as "[]".
    destruct o as [?|?|?|c|?]; try by iDestruct (ERROR_elim with "H") as "[]".
    have [o' [Hsym' Hle]] := syms_compat _ _ Hsub cnd _ Hsym.
    destruct o' as [?|?|?|c'|?]; try by rewrite /ObjValue_ler /= in Hle.
    have Hty_eq : type_of_value (Oconstructor c) = type_of_value (Oconstructor c').
    { by destruct (type_of_value_ObjValue_ler _ _ Hle) as [?|(?&?&Ht&_)]. }
    iRevert "H". rewrite Hty_eq. iIntros "H".
    destruct (marg_types (type_of_value (Oconstructor c'))) as [[ts ar]|] eqn:Hm;
      last by iDestruct "H" as %[].
    have Hp := plan_init_ctor tu' ρ ty' this cnd es ty K _ _ _ Hd' Hc Hsym'.
    rewrite Hm in Hp.
    destruct ar; last by iApply mwp_loop; rewrite Hp.
    move: Hp. case_match eqn:Hg => Hp; last by iApply mwp_loop; rewrite Hp.
    move: Hg => /andb_prop [/bool_decide_eq_true Hlen Hsc].
    iApply mwp_claim_obj; first by rewrite Hp.
    iIntros "!> #T B".
    rewrite wp_args_definite //= /wp.WPE.nd_seqs.
    have -> : map (fun '(t, e) => item_m tu ρ (CIarg t e)) (combine ts es) =
              map (item_m tu ρ) (map (fun '(t, e) => CIarg t e) (combine ts es)).
    { rewrite map_map. by apply map_ext => -[t e]. }
    iApply (args_nd_sound _ _ _ _
              (fun ps fs => ▷ (this |-> tblockR (Tnamed cls) (cQp.mut 1) -∗
                 wp_fptr (type_of_value (Oconstructor c')) (_global cnd) (this :: ps)
                   (fun r => interp tu (FreeTemps.seqs_rev (early_destroy tu
                      (zip_with (fun '((ty, _) : type * Expr) (p : ptr) => (ty, p)) (combine ts es) ps)))
                      (r |-> primR Tvoid (cQp.mut 1) Vvoid ∗ Q fs))))%I
              _ _ Hsub
              (length (map (item_m tu ρ) (map (fun '(t, e) => CIarg t e) (combine ts es))))
              (map (fun '(t, e) => CIarg t e) (combine ts es)) nil with "M H").
    { by rewrite length_map. }
    iIntros (acc) "H". simpl.
    iApply mwp_tau; first done. iNext.
    iSpecialize ("H" with "B").
    rewrite wp_fptr_unseal. iApply (wp_fptr_m_elim with "H").
    iIntros (r) "H". wp_tau.
    rewrite early_destroy_scalar //; last exact: scalar_params_of.
    iApply (interp_sound with "M H"); first done.
    iIntros "[R Q]". wp_tau.
    iApply (ctor_result_sound with "R").
    iIntros "!> !> !>". iApply ("HK" with "[] Q").
    iIntros (ty'' Hty''). rewrite reference_to_erase -(erase_qualifiers_equiv _ _ Hty'').
    rewrite (erase_qualifiers_named _ _ _ Hd). by iApply type_ptr_reference_to.
  Qed.
  (** ** The callee side *)

  (** The end of a function that returns <<void>> ([Kreturn_void]): the
      machine allocates the result object ([KFcallee]). *)
  Lemma return_void_sound rt (Q : ptr -> epred) K Φ :
    rt = Normal \/ rt = ReturnVoid ->
    (∀ pr, Q pr -∗ WPm (Fret (Robj pr), K) Φ) -∗
    (▷ ∀ p : ptr, p |-> primR Tvoid (cQp.mut 1) Vvoid -∗ Q p) -∗
    WPm (Fret Rdone, KFcallee Tvoid rt :: K) Φ.
  Proof.
    iIntros (Hrt) "HK Q".
    iApply mwp_alloc; first by destruct Hrt as [-> | ->].
    iIntros "!>" (pr) "Hp". wp_tau. iApply "HK". iApply "Q".
    rewrite primR.unlock initializedR.unlock !_at_sep _at_only_provable _at_pureR
      _at_tptsto_fuzzyR.
    iSplit; first done.
    iSplit; first by iApply has_type_prop_has_type_noptr; [done|iPureIntro; apply has_type_prop_void].
    iExists Vundef; iSplit; first done.
    by rewrite _at_tptstoR.
  Qed.

  (** The epilog of a destructor of a class of [struct_scalars]
      ([wp_dtor]): the destruction of the fields, of the identity, then the
      end of the object ([Aclose_struct]) and the result. *)
  Lemma dtor_epilog_sound tu cls st flds (thisp : ptr) rt (Q : ptr -> epred) K Φ :
    tu.(types) !! cls = Some (Gstruct st) ->
    (genv_tu σ).(types) !! cls = Some (Gstruct st) ->
    struct_scalars st = Some flds ->
    rt = Normal \/ rt = ReturnVoid ->
    (thisp |-> structR cls (cQp.mut 1) **
     wpd_members tu cls thisp st.(s_fields)
       (wp_revert_identity thisp tu cls
          (wpd_bases tu cls thisp (List.map fst st.(s_bases))
             (thisp |-> tblockR (Tnamed cls) (cQp.mut 1) -*
              |={⊤}=> |> Forall p : ptr, p |-> primR Tvoid (cQp.mut 1) Vvoid -* Q p)))) -∗
    (∀ pr, Q pr -∗ WPm (Fret (Robj pr), K) Φ) -∗
    WPm (Fret (Rstmt rt), KFdtor cls thisp :: K) Φ.
  Proof.
    iIntros (Hcls Hσ Hst Hrt) "[S W] HK".
    have [Hb [Hv Hf]] := struct_scalars_inv _ _ Hst.
    rewrite structR.unlock _at_as_Rep.
    iMod (wpd_members_scalars with "W") as "[F W]"; first done.
    rewrite /wp_revert_identity Hb /=.
    iDestruct "W" as "[_ W]".
    iDestruct (identity_emp tu cls st false [] (cQp.mut 1) thisp Hσ Hcls Hb Hv) as "[_ U]".
    iDestruct ("W" with "U") as "W".
    iApply (mwp_close_struct with "S F"); [by destruct Hrt as [-> | ->]|done|done|].
    iIntros "!> B". iMod ("W" with "B") as "W".
    by iApply (return_void_sound with "HK"); first by left.
  Qed.

  Lemma dtor_at_ok_sound tu :
    tu ⊧ σ -> forall (d : Dtor) (p : ptr),
    dtor_at d p ⊢ ∀ ls Q, wp_dtor tu d ls Q -∗ wp_fptr (type_of_value (Odestructor d)) p ls Q.
  Proof using WM MD.
    intros Hmod d p. iIntros "#C" (ls Q) "W". rewrite wp_fptr_unseal /wp_fptr_m.
    iModIntro. iSplit.
    { iPureIntro. rewrite /type_of_value /=. by eexists (d_cc d), Ar_Definite, _, _. }
    iIntros (K Φ) "HK". rewrite wp_dtor.unlock.
    destruct (d_body d) as [b|] eqn:Hbody; last by iDestruct (ERROR_elim with "W") as "[]".
    iApply (mwp_call _ _ _ (Odestructor d)); [done|by rewrite /= Hbody|].
    iSplit; first by iIntros (m0) "Hm"; iApply (mem_interp_dtor_at with "Hm C"); rewrite Hbody.
    rewrite /enter_code Hbody.
    have Hsub : sub_module tu (genv_tu σ) by exact: genv_compat_submodule.
    destruct ls as [|thisp [|? ?]]; try by iDestruct (ERROR_elim with "W") as "[]".
    destruct (types tu !! d_class d) as [g|] eqn:Hcls;
      last by iDestruct (ERROR_elim with "W") as "[]".
    destruct g; try by iDestruct (ERROR_elim with "W") as "[]".
    { (* A union: the machine loops. *)
      rewrite (sub_module_preserves_gunion _ _ _ _ Hsub Hcls).
      iIntros "!> _". by iApply mwp_loop. }
    rename s into st.
    have Hσ := sub_module_preserves_gstruct _ _ _ _ Hsub Hcls. rewrite Hσ.
    destruct (struct_scalars st) as [flds|] eqn:Hst;
      last by iIntros "!> _"; iApply mwp_loop.
    iIntros "!> #M".
    destruct b as [|s|s]; simpl.
    - iMod "W". iApply mwp_tau; first done. iNext. wp_tau. iMod "W".
      iApply (dtor_epilog_sound with "W HK"); [done..|by left].
    - rewrite wp_unseal.
      iApply ("W" $! (genv_tu σ) with "[//] M"). iIntros (rt _) "Q".
      destruct rt; try by iDestruct "Q" as "[]".
      all: iApply (dtor_epilog_sound with "Q HK"); [done..|by auto].
    - rewrite wp_unseal.
      iApply ("W" $! (genv_tu σ) with "[//] M"). iIntros (rt _) "Q".
      destruct rt; try by iDestruct "Q" as "[]".
      all: iApply (dtor_epilog_sound with "Q HK"); [done..|by auto].
  Qed.

  (** The statement agrees with the axiom of [compile.v]. *)
  Goal ltac:(let T := type of (@dtor_at_ok thread_info Σ CL σ) in exact T).
  Proof using WM MD. exact: dtor_at_ok_sound. Qed.

  (** The binding of the parameters of a constructor ([bind_sound]). *)
  Lemma cbind_sound tu ts args (ρ : option ptr -> region) racc cls (thisp : ptr) items body
      (Q : region -> list (ptr * decltype) -> epred) K Φ :
    bind_vars tu Ar_Definite ts args ρ Q -∗
    (∀ ρ' consts, Q ρ' consts -∗
       WPm (Fcbind nil nil ρ' (rev consts ++ racc) cls thisp items body, K) Φ) -∗
    WPm (Fcbind ts args (ρ None) racc cls thisp items body, K) Φ.
  Proof.
    elim: ts args ρ racc Q => [|[x ty] ts IH] [|pa args] ρ racc Q /=.
    - iIntros "Q HK". by iApply ("HK" $! _ nil with "Q").
    - iIntros "Q". by iDestruct (ERROR_elim with "Q") as "[]".
    - iIntros "Q". by iDestruct (ERROR_elim with "Q") as "[]".
    - destruct (q_const (decompose_type ty).1) eqn:Hq.
      + iIntros "W HK". rewrite wp_const_unfold.
        iApply mwp_tau; first by rewrite /= Hq. iNext.
        iApply "W". iIntros "W". wp_tau.
        iApply (IH with "W"). iIntros (ρ' consts) "Q".
        iSpecialize ("HK" $! ρ' ((pa, _) :: consts) with "Q").
        by rewrite /= -app_assoc.
      + iIntros "W HK". iApply mwp_tau; first by rewrite /= Hq. iNext.
        iApply (IH with "W HK").
  Qed.

  (** The default initialization of a scalar member: the logic has none for
      a <<const>> member ([ERROR]). *)
  Lemma default_initialize_scalar tu qty (p : ptr) ty c Q :
    scalar_type qty = Some (ty, c) ->
    default_initialize tu qty p Q -∗ tptsto ty (cQp.mut 1) p Vundef -∗
    |={⊤}=> Q FreeTemps.id.
  Proof.
    destruct c; last exact: default_initialize_sound.
    move: ty. induction qty => ty Hs; iIntros "H Hp"; rewrite default_initialize_unfold.
    all: try (by move: Hs; rewrite /scalar_type).
    all: try (by move: Hs; rewrite /scalar_type /=; case: (q_volatile _)).
    move: Hs. rewrite /scalar_type decompose_type_qual /=.
    destruct (decompose_type qty) as [cv rty] eqn:Hd; simpl => Hs.
    destruct (q_volatile q) eqn:Hv.
    { iMod "H". by iDestruct (UNSUPPORTED_elim with "H") as "[]". }
    destruct (q_const q) eqn:Hc; first by try iMod "H"; iDestruct (ERROR_elim with "H") as "[]".
    iApply (IHqty with "H Hp"). rewrite /scalar_type Hd /=.
    move: Hs. by destruct q, cv.
  Qed.

  Lemma filter_member_init (P : Initializer -> bool) inits i is' :
    List.filter P inits = i :: is' -> P i = true.
  Proof using.
    move=> Hf. have : In i (List.filter P inits) by rewrite Hf; left.
    by move=> /filter_In [_ ?].
  Qed.

  (** The initialization of the members ([wpi_members] and [Finits]). The
      machine gives each field, uninitialized, to its initializer. *)
  Lemma inits_sound tu tu' ρ cls (thisp : ptr) inits fields flds items Q K Φ :
    sub_module tu tu' ->
    FIELDS fields = Some flds ->
    mapM (fun m => (fun oe => (m.(mem_type), m.(mem_name), oe)) <$> member_init inits m)
      fields = Some items ->
    denoteModule tu' -∗
    ([∗ list] f ∈ flds, tptsto f.2 (cQp.mut 1) (thisp ,, o_field σ (Field cls f.1)) Vundef) -∗
    wpi_members tu ρ cls thisp inits fields Q -∗
    (Q -∗ WPm (Fret Rdone, K) Φ) -∗
    WPm (Finits tu' ρ cls thisp items, K) Φ.
  Proof.
    move=> Hsub. elim: fields flds items Q K => [|m fs IH] flds items Q K /=.
    - move=> [<-] [<-]. iIntros "#M _ H HK". wp_tau. by iApply "HK".
    - destruct (scalar_type (mem_type m)) as [[ty c]|] eqn:Hs => //=.
      destruct (mapM _ fs) as [fl'|] eqn:Hfs => //= -[<-].
      rewrite /member_init.
      destruct (List.filter _ inits) as [|i [|i' is']] eqn:Hfl => //=.
      + case/bind_Some => it' [Hits [<-]].
        iIntros "#M [Hp F] H HK". wp_tau.
        iMod (default_initialize_scalar with "H Hp") as "H"; first done.
        rewrite interp_unfold /=. iMod "H".
        iApply (IH with "M F H HK"); done.
      + have Hi := filter_member_init _ _ _ _ Hfl.
        destruct (init_path i) as [|x| |] eqn:Hpath => //=.
        all: try by case/bind_Some => ? [_ ?].
        case/bind_Some => it' [Hits [<-]].
        iIntros "#M [Hp F] H HK".
        move: Hi => /= /bool_decide_eq_true Hx. subst x.
        wp_tau.
        rewrite /wpi /=.
        iApply (initialize_sound with "M H [Hp]"); first done.
        { iIntros (ty' c' Hs'). rewrite Hs in Hs'. by case: Hs' => <- _. }
        iIntros (free) "H". wp_tau.
        iApply (interp_sound with "M H"); first done.
        iIntros "H". wp_tau.
        iApply (IH with "M F H HK"); done.
  Qed.

  Lemma fields_svalid cls fields flds (thisp : ptr) :
    FIELDS fields = Some flds ->
    ([∗ list] f ∈ flds, tptsto f.2 (cQp.mut 1) (thisp ,, o_field σ (Field cls f.1)) Vundef) ⊢
    ([∗ list] f ∈ flds, tptsto f.2 (cQp.mut 1) (thisp ,, o_field σ (Field cls f.1)) Vundef) ∗
    [∗ list] m ∈ fields, thisp |-> (_field (Field cls m.(mem_name)) |-> reference_toR m.(mem_type)).
  Proof.
    elim: fields flds => [|m fs IH] flds /=; first by move=> [<-] /=; iIntros "$".
    destruct (scalar_type (mem_type m)) as [[ty c]|] eqn:Hs => //=.
    case/bind_Some => fl' [Hfs [<-]] /=.
    iIntros "[Hp F]". iDestruct (observe (reference_to ty _) with "Hp") as "#R".
    iDestruct (IH with "F") as "[$ $]"; first done. iFrame "Hp".
    rewrite _at_offsetR _at_reference_toR.
    have [He _] := scalar_type_erase _ _ _ Hs. subst ty.
    first [by rewrite reference_to_erase | by rewrite -reference_to_erase].
  Qed.

  (** The strict validity of the object and of its fields
      ([svalid_members]) follows from the padding and from the fields. *)
  Lemma svalid_members_intro cls fields flds (thisp : ptr) :
    FIELDS fields = Some flds ->
    struct_padding thisp cls (cQp.mut 1) -∗
    ([∗ list] f ∈ flds, tptsto f.2 (cQp.mut 1) (thisp ,, o_field σ (Field cls f.1)) Vundef) -∗
    struct_padding thisp cls (cQp.mut 1) ∗
    ([∗ list] f ∈ flds, tptsto f.2 (cQp.mut 1) (thisp ,, o_field σ (Field cls f.1)) Vundef) ∗
    thisp |-> svalid_members cls ((fun m => (m.(mem_name), m.(mem_type))) <$> fields).
  Proof.
    move=> Hf. iIntros "S F".
    iDestruct (observe (type_ptr (Tnamed cls) thisp) with "S") as "#T".
    iFrame "S". rewrite svalid_members.unlock _at_sep _at_reference_toR _at_big_sepL big_sepL_fmap /=.
    iDestruct (fields_svalid with "F") as "[$ $]"; first done.
    by iApply type_ptr_reference_to.
  Qed.

  Lemma ctor_at_ok_sound tu :
    tu ⊧ σ -> forall (c : Ctor) (p : ptr),
    ctor_at c p ⊢ ∀ ls Q, wp_ctor tu c ls Q -∗ wp_fptr (type_of_value (Oconstructor c)) p ls Q.
  Proof using WM MD.
    intros Hmod c p. iIntros "#C" (ls Q) "W". rewrite wp_fptr_unseal /wp_fptr_m.
    iModIntro. iSplit.
    { iPureIntro. rewrite /type_of_value /=. by eexists (c_cc c), (c_arity c), _, _. }
    iIntros (K Φ) "HK". rewrite wp_ctor.unlock.
    destruct (c_body c) as [b|] eqn:Hbody; last by iDestruct (ERROR_elim with "W") as "[]".
    iApply (mwp_call _ _ _ (Oconstructor c)); [done|by rewrite /= Hbody|].
    iSplit; first by iIntros (m0) "Hm"; iApply (mem_interp_ctor_at with "Hm C"); rewrite Hbody.
    rewrite /enter_code Hbody.
    have Hsub : sub_module tu (genv_tu σ) by exact: genv_compat_submodule.
    destruct b as [|ib|ib]; simpl; try by iIntros "!> _"; iApply mwp_loop.
    destruct (c_arity c) eqn:Har; last by iIntros "!> _"; iApply mwp_loop.
    destruct ls as [|thisp args]; first by iDestruct (ERROR_elim with "W") as "[]".
    destruct (types tu !! c_class c) as [g|] eqn:Hcls;
      last by iDestruct (ERROR_elim with "W") as "[]".
    destruct g; try by iDestruct (ERROR_elim with "W") as "[]".
    { (* A union: the machine loops. *)
      rewrite (sub_module_preserves_gunion _ _ _ _ Hsub Hcls).
      iIntros "!> _". by iApply mwp_loop. }
    rename s into st.
    have Hσ := sub_module_preserves_gstruct _ _ _ _ Hsub Hcls. rewrite Hσ.
    destruct (struct_scalars st) as [flds|] eqn:Hst;
      last by iIntros "!> _"; iApply mwp_loop.
    destruct (ctor_items ib.1 st) as [items|] eqn:Hit;
      last by iIntros "!> _"; iApply mwp_loop.
    destruct (List.find _ ib.1) as [i|] eqn:Hfind;
      first by iIntros "!> _"; iApply mwp_loop.
    have [Hb [Hv Hf]] := struct_scalars_inv _ _ Hst.
    iDestruct "W" as "[B W]".
    iIntros "!> #M".
    iApply (mwp_open_struct with "B"); [done|done|done|].
    iIntros "!> S F".
    iApply (cbind_sound with "W"). iIntros (ρ consts) "W". rewrite app_nil_r.
    wp_tau.
    rewrite /wp_struct_initializer_list Hfind Hb /=.
    iDestruct (svalid_members_intro with "S F") as "(S & F & V)"; first done.
    iSpecialize ("W" with "V").
    (* The identity of the object ([wp_init_identity]) is empty. *)
    iDestruct "W" as "[_ W]".
    iDestruct (identity_emp tu (c_class c) st true [c_class c] (cQp.mut 1) thisp Hσ Hcls Hb Hv)
      as "[D _]".
    iSpecialize ("W" with "D").
    iApply (inits_sound with "M F W"); [exact: Hsub|exact: Hf|exact: Hit|].
    iIntros "W". wp_tau.
    iSpecialize ("W" with "[S]"); first by rewrite structR.unlock _at_as_Rep.
    rewrite wp_unseal.
    iApply ("W" $! (genv_tu σ) with "[//] M"). iIntros (rt _) "Q".
    rewrite /Kcleanup /Kat_exit /=. wp_tau.
    rewrite -(app_nil_r (rev consts)). iApply (mutables_sound with "Q").
    iIntros "Q". wp_tau.
    destruct rt; try by iDestruct "Q" as "[]".
    all: iMod "Q"; iApply (return_void_sound with "HK Q"); by auto.
  Qed.

  (** The statement agrees with the axiom of [compile.v]. *)
  Goal ltac:(let T := type of (@ctor_at_ok thread_info Σ CL σ) in exact T).
  Proof using WM MD. exact: ctor_at_ok_sound. Qed.

  (** The initialization of the fields in order ([wp_each] and [Feach]). *)
  Lemma each_sound tu tu' ρ cls (thisp : ptr) fields flds es free Q K Φ :
    sub_module tu tu' -> FIELDS fields = Some flds -> length es = length fields ->
    denoteModule tu' -∗
    ([∗ list] f ∈ flds, tptsto f.2 (cQp.mut 1) (thisp ,, o_field σ (Field cls f.1)) Vundef) -∗
    wp_each tu ρ ((fun '(m, e) => (thisp ,, _field (Field cls m.(mem_name)), m.(mem_type), e))
                    <$> combine fields es) free Q -∗
    (∀ free', Q free' -∗ WPm (Fret (Rtemps free'), K) Φ) -∗
    WPm (Feach tu' ρ ((fun '(m, e) => (thisp ,, _field (Field cls m.(mem_name)), m.(mem_type), e))
                        <$> combine fields es) free, K) Φ.
  Proof.
    move=> Hsub. elim: fields flds es free => [|m fs IH] flds [|e es] free Hf Hlen //=;
      iIntros "#M F H HK".
    - wp_tau. by iApply "HK".
    - move: Hf => /=.
      destruct (scalar_type (mem_type m)) as [[ty c]|] eqn:Hs => //=.
      case/bind_Some => fl' [Hfs [<-]].
      iDestruct "F" as "[Hp F]". wp_tau.
      iApply (initialize_sound with "M H [Hp]"); first done.
      { iIntros (ty' c' Hs'). rewrite Hs in Hs'. by case: Hs' => <- _. }
      iIntros (free') "H". wp_tau.
      iApply (IH with "M F H HK"); [done|by move: Hlen => /= [->]].
  Qed.

  Lemma wp_init_initlist_struct_sound : RULE (@wp_init_initlist_struct).
  Proof.
    intros tu ρ cls base cv es ty Q Hd. rewrite wp_init_unseal.
    iIntros "H" (tu' Hsub) "#M". iIntros (ty' Hty K Φ) "HK".
    have Hd' := decompose_type_named_equiv _ _ _ _ Hty Hd.
    have Hel : array_elem ty = None.
    { destruct ty => //. all: by simpl in Hd. }
    destruct (q_const cv) eqn:Hc; first by iApply mwp_loop; rewrite /= Hel Hd' Hc.
    destruct (types tu !! cls) as [g|] eqn:Hcls; last by iDestruct "H" as %[].
    destruct g as [|?|st|???|??|?|?|?]; try by iDestruct "H" as %[].
    have Hcls' := sub_module_preserves_gstruct _ _ _ _ Hsub Hcls.
    iDestruct (observe [| tu' ⊧ σ |] with "M") as %Hmod.
    have Hσ := sub_module_preserves_gstruct _ _ _ _ (genv_compat_submodule _ _ Hmod) Hcls'.
    destruct (struct_scalars st) as [flds|] eqn:Hst;
      last by iApply mwp_loop; rewrite /= Hel Hd' Hc Hcls' Hst.
    rewrite /wp_struct_initlist.
    destruct (bool_decide (length es = length (s_bases st) + length (s_fields st))) eqn:Hlen;
      last by iDestruct "H" as %[].
    iApply mwp_claim_obj; first by rewrite /= Hel Hd' Hc Hcls' Hst Hlen.
    iIntros "!> #T B".
    iApply (mwp_open_struct with "B"); [done|exact Hσ|exact Hst|].
    iIntros "!> S F".
    have [Hb [Hv Hf]] := struct_scalars_inv _ _ Hst.
    move: Hlen. rewrite Hb /= => /bool_decide_eq_true Hlen.
    (* The identity of the object ([wp_init_identity]) is empty. *)
    iDestruct "H" as "[_ H]".
    iDestruct (identity_emp tu cls st true [cls] (cQp.mut 1) base Hσ Hcls Hb Hv) as "[D _]".
    iSpecialize ("H" with "D").
    iApply (each_sound with "M F H"); [done|done|done|].
    iIntros (free) "H".
    iSpecialize ("H" with "[S]"); first by rewrite structR.unlock _at_as_Rep.
    iApply ("HK" with "[] H").
    iIntros (ty'' Hty''). rewrite reference_to_erase -(erase_qualifiers_equiv _ _ Hty'').
    rewrite (erase_qualifiers_named _ _ _ Hd). by iApply type_ptr_reference_to.
  Qed.

  (** This rule stays vacuous: the type is an array type, and [plan_init]
      loops on an [Econstructor] that does not initialize a class object.
      The machine does not support arrays of class type. *)
  Lemma wp_init_default_array_sound : RULE (@wp_init_default_array).
  Proof.
    intros tu ρ ty ety sz base cnd args Q _. rewrite wp_init_unseal.
    iIntros "_" (tu' Hsub) "#M". iIntros (ty' Hty K Φ) "HK".
    iApply mwp_loop.
    destruct (decompose_type ty') as [cv t] eqn:Hd.
    destruct t; rewrite /= Hd //.
    have Hty' : ty' ≡ Tarray ety sz by symmetry.
    have H := decompose_type_named_equiv _ _ _ _ Hty' Hd. by simpl in H.
  Qed.
End with_cpp.
