(*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)

(** * Soundness of the rules for local arrays of scalars

The machine supports the local variables of type [Tarray ety sz] with
[0 < sz] and a scalar element type [ety] ([array_scalar]):

- The declaration allocates the array ([Aalloc_array]). The machine keeps
  the uninitialized elements.
- The initialization ([Finit]: [wp_init_initlist_array],
  [wp_init_implicit_init_array]) first takes the elements from the machine
  ([Aclaim_array]): the program then owns [type_ptr (Tarray ety sz) p] and
  the uninitialized elements. Then the machine initializes the elements in
  the order of the rule.
- A declaration without an initializer takes the elements at once
  ([default_initialize_array]: the elements stay uninitialized).
- The end of the scope frees the elements, the last element first
  ([wp_destroy_array], [arr_frees]).

Nested arrays and arrays of class type loop. *)

Require Import skylabs.iris.extra.proofmode.proofmode.
Require Import skylabs.iris.extra.bi.errors.

Require Import skylabs.lang.cpp.logic.
Require Import skylabs.lang.cpp.model.opsem.sound_base.
Require Import skylabs.lang.cpp.model.opsem.aux_sound.

#[local] Set Printing Coercions.
#[local] Open Scope free_scope.

(** ** Facts about types *)

(** [erase_qualifiers] respects the equivalence of types. Thus the machine
    can read the size of an array from the dynamic type of [wp_init]. *)
Lemma erase_qualifiers_equiv (t u : type) : t ≡ u -> erase_qualifiers t = erase_qualifiers u.
Proof.
  induction 1; simpl; try congruence.
  by rewrite !map_app.
Qed.

Lemma take_qualifiers_decompose_type t : take_qualifiers t = (decompose_type t).1.
Proof. by rewrite /take_qualifiers qual_norm_decompose_type. Qed.

(** The type that [scalar_type] gives is the erased type, and a heap type. *)
Lemma scalar_type_erase qty ty c :
  scalar_type qty = Some (ty, c) ->
  ty = erase_qualifiers qty /\ to_heap_type qty = ty /\
  match ty with
  | Tptr _ | Tmember_pointer _ _ | Tbool | Tnum _ _ | Tchar_ _ | Tenum _
  | Tfloat_ _ | Tnullptr => True
  | _ => False
  end.
Proof.
  rewrite /scalar_type /to_heap_type erase_qualifiers_decompose_type.
  destruct (decompose_type qty) as [cv t]; simpl.
  destruct (q_volatile cv) => //. by destruct t => // -[<- _].
Qed.

Lemma get_default_not_raw t v : get_default t = Some v -> ~~ is_raw v.
Proof. induction t => //= -[<-] //. Qed.

Lemma get_default_not_enum t v gn :
  get_default t = Some v -> erase_qualifiers t = Tenum gn -> False.
Proof. induction t => //=; try (by move=> [<-]); eauto. Qed.

(** The initializers of [wp_array_init_fill] ([initlist_exprs]). *)
Lemma initlist_exprs_length es fill sz es' :
  initlist_exprs es fill sz = Some es' -> length es' = N.to_nat sz.
Proof.
  rewrite /initlist_exprs.
  destruct (N.of_nat (length es) ?= sz)%N eqn:Hc => //.
  - move=> [<-]. apply N.compare_eq_iff in Hc. lia.
  - destruct fill as [f|] => //= -[<-].
    rewrite /fill_initlist length_app /replicateN length_replicate.
    have := proj1 (N.compare_lt_iff _ _) Hc. lia.
Qed.

(** The uninitialized elements of the array at [p]. *)
#[local] Notation ELEMS ty p l :=
  ([∗ list] i ∈ l, tptsto ty (cQp.mut 1) (p .[ ty ! Z.of_N i ]) Vundef)%I (only parsing).

(** ** Lifting lemmas *)

Section lifting.
  Context {thread_info : biIndex} {Σ : gFunctors} {CL : cpp_logic thread_info Σ}.
  Context {σ : genv} {MM : MachineMem} {SI : StateInterp σ}.

  Lemma mwp_alloc_array c ty n k Φ :
    plan σ c = Aalloc_array ty n k ->
    ▷ (∀ p, WPm (k p) Φ) ⊢ WPm c Φ.
  Proof.
    iIntros (Hp) "H". iLöb as "IH". iApply mwp_lift; first by rewrite Hp.
    iIntros (m) "Hm". iApply fupd_mask_intro; first set_solver. iIntros "Hclose".
    iSplit. { iPureIntro. exists c, m. rewrite /mstep Hp /=. by right. }
    iIntros "!>" (c1 m'). rewrite /mstep Hp /=.
    iIntros ([[p [Ha ->]]|[-> ->]]); iMod "Hclose" as "_".
    - iMod (mem_interp_alloc_array with "Hm") as "$"; first done.
      iModIntro. by iApply "H".
    - iModIntro. iFrame "Hm". by iApply "IH".
  Qed.

  Lemma mwp_claim_array c ty n p c' Φ :
    plan σ c = Aclaim_array ty n p c' ->
    ▷ (type_ptr (Tarray ty n) p -∗ ELEMS ty p (seqN 0 n) -∗ WPm c' Φ) ⊢ WPm c Φ.
  Proof.
    iIntros (Hp) "H". iLöb as "IH". iApply mwp_lift; first by rewrite Hp.
    iIntros (m) "Hm". iApply fupd_mask_intro; first set_solver. iIntros "Hclose".
    iSplit. { iPureIntro. exists c, m. rewrite /mstep Hp /=. by right. }
    iIntros "!>" (c1 m'). rewrite /mstep Hp /=.
    iIntros ([[Ha ->]|[-> ->]]); iMod "Hclose" as "_".
    - iMod (mem_interp_claim_array with "Hm") as "($ & T & E)"; first done.
      iModIntro. by iApply ("H" with "T E").
    - iModIntro. iFrame "Hm". by iApply "IH".
  Qed.
End lifting.

Section with_cpp.
  Context {thread_info : biIndex} {Σ : gFunctors} {CL : cpp_logic thread_info Σ}.
  Context {σ : genv} {MM : MachineMem} {SI : StateInterp σ}.
  Context {MD : MachineDet} {OM : OperatorMono} {WM : WpModel}.

  #[local] Set Default Proof Using "WM".

  (** The statement of the axiom [ax] of BRiCk. *)
  #[local] Notation RULE ax :=
    ltac:(let T := type of (ax thread_info Σ CL σ) in exact T) (only parsing).

  (** ** Facts about the predicates *)

  Lemma type_ptr_reference_to ty p : type_ptr ty p ⊢ reference_to ty p.
  Proof.
    iIntros "#T". iDestruct (type_ptr_strict_valid with "T") as "#S".
    iDestruct (type_ptr_aligned_pure with "T") as %Ha.
    iApply (reference_to_intro with "S"). rewrite has_type_ptr'. iSplit; last done.
    by iApply strict_valid_valid.
  Qed.

  (** The result of [wp_init] for an array: [reference_to] at each type
      that is equivalent to the type of the array. *)
  Lemma array_reference_to ety ety0 sz p :
    ety0 = erase_qualifiers ety ->
    type_ptr (Tarray ety0 sz) p ⊢
    ∀ ty'' : type, [| equiv (A:=type) (Tarray ety sz) ty'' |] -∗ reference_to ty'' p.
  Proof.
    iIntros (->) "#T". iIntros (ty'' Hty).
    rewrite reference_to_erase -(erase_qualifiers_equiv _ _ Hty) /=.
    by iApply type_ptr_reference_to.
  Qed.

  (** An array of initialized elements of a scalar type. *)
  Lemma arrayR_from_elems ty q v p n :
    is_Some (size_of σ ty) -> ~~ is_raw v ->
    has_type v ty -∗ valid_ptr p -∗
    ([∗ list] i ∈ seqN 0 n, tptsto ty q (p .[ ty ! Z.of_N i ]) v) -∗
    p |-> arrayR ty (primR ty q) (replicateN n v).
  Proof.
    intros Hsz Hraw. induction n as [|n IH] using N.peano_ind; iIntros "#T #V E".
    - rewrite replicateN_0 arrayR_nil _at_sep _at_validR _at_only_provable. by iSplit.
    - rewrite seqN_S_end_app big_sepL_app /=. iDestruct "E" as "[E [En _]]".
      rewrite -N.add_1_r replicateN_succ' arrayR_snoc _at_sep _at_offsetR _at_sep.
      rewrite /replicateN length_replicate N_nat_Z _at_type_ptrR _at_primR _at_tptsto_fuzzyR.
      iDestruct (observe (type_ptr _ _) with "En") as "#Tn".
      iFrame "Tn T". iSplitL "E"; first by iApply (IH with "T V E").
      iSplit; first done. iExists v. rewrite _at_tptstoR. iFrame "En". iPureIntro. apply Veq_refl.
  Qed.

  (** ** Initialization *)

  (** The initializers of [wp_array_init_fill]. *)
  Lemma wp_array_init_fill_exprs tu ρ ety base ls fill sz Q :
    wp_array_init_fill tu ρ ety base ls fill sz Q ⊢
    ∃ es', [| initlist_exprs ls fill sz = Some es' |] ∗
      wp_array_init tu ρ ety base es' 0 FreeTemps.id
        (fun free => base |-> type_ptrR (Tarray (erase_qualifiers ety) sz) -∗ Q free).
  Proof.
    rewrite /wp_array_init_fill /initlist_exprs.
    destruct (N.of_nat (length ls) ?= sz)%N.
    - iIntros "H". by iExists ls; iFrame.
    - destruct fill as [f|]; last by iIntros "[]".
      iIntros "H". by iExists _; iFrame.
    - by iIntros "[]".
  Qed.

  (** The initialization of the elements [n], [n + 1], ... ([wp_array_init]
      and [Finitlist]). *)
  Lemma initlist_sound tu tu' ρ ety ety0 c p es n free Q K Φ :
    sub_module tu tu' -> scalar_type ety = Some (ety0, c) ->
    denoteModule tu' -∗
    wp_array_init tu ρ ety p es (Z.of_N n) free Q -∗
    ELEMS ety0 p (seqN n (N.of_nat (length es))) -∗
    (∀ free', Q free' -∗ WPm (Fret (Rtemps free'), K) Φ) -∗
    WPm (Finitlist tu' ρ ety p es (Z.of_N n) free, K) Φ.
  Proof.
    move=> Hsub Hs. have [He _] := scalar_type_erase _ _ _ Hs.
    elim: es n free => [|e es IH] n free; iIntros "#M H E HK".
    - wp_tau. by iApply "HK".
    - rewrite length_cons Nat2N.inj_succ seqN_S_start /=. iDestruct "E" as "[Ee E]".
      wp_tau. iApply (initialize_sound with "M H [Ee]"); first done.
      { iIntros (ty' c' Hs'). rewrite Hs in Hs'. simplify_eq. done. }
      iIntros (free') "H". wp_tau.
      rewrite -N2Z.inj_succ. iApply (IH with "M H E HK").
  Qed.

  Lemma wp_init_initlist_array_sound : RULE (@wp_init_initlist_array).
  Proof.
    intros tu ρ ls fill ty ety sz base Q Harr. rewrite wp_init_unseal.
    iIntros "H" (tu' Hsub) "#M". iIntros (ty' Hty K Φ) "HK".
    have Hel : array_elem ty = Some ety by destruct ty; simpl in Harr; try contradiction; subst.
    have Her : erase_qualifiers ty' = Tarray (erase_qualifiers ety) sz
      by rewrite -(erase_qualifiers_equiv _ _ Hty).
    iDestruct (wp_array_init_fill_exprs with "H") as (es' Hes) "H".
    destruct (scalar_type ety) as [[ety0 c]|] eqn:Hs;
      last by iApply mwp_loop; rewrite /= Hel Her Hs.
    have [He _] := scalar_type_erase _ _ _ Hs.
    iApply mwp_claim_array.
    { by rewrite /= Hel Her Hs Hes -He bool_decide_true. }
    iIntros "!> #T E".
    iApply (initlist_sound _ _ _ _ _ _ _ _ 0 with "M H [E]"); [done|done| |].
    { by rewrite (initlist_exprs_length _ _ _ _ Hes) N2Nat.id. }
    iIntros (free) "Q". iApply ("HK" with "[] [Q]").
    - by iApply array_reference_to.
    - iApply "Q". rewrite _at_type_ptrR -He. done.
  Qed.

  (** The stores of the value [v] to the elements [l] ([Ffill]). *)
  Lemma fill_sound ty c p v l K Φ :
    has_type v ty -∗ ELEMS ty p l -∗
    (([∗ list] i ∈ l, tptsto ty (cQp.mk c 1) (p .[ ty ! Z.of_N i ]) v) -∗
       WPm (Fret (Rtemps 1), K) Φ) -∗
    WPm (Ffill ty c p v l, K) Φ.
  Proof.
    elim: l => [|i l IH] /=; iIntros "#T E HK".
    - wp_tau. by iApply "HK".
    - iDestruct "E" as "[Ei E]".
      iApply (mwp_store _ _ _ _ _ _ _ v with "T Ei"); [done|apply Veq_refl|].
      iIntros "!> Ei". iApply (IH with "T E"). iIntros "E". iApply "HK". iFrame.
  Qed.

  Lemma wp_init_implicit_init_array_sound : RULE (@wp_init_implicit_init_array).
  Proof.
    intros tu ρ sz ety base aty d Q Harr Hd cv ety'. subst cv ety'.
    rewrite wp_init_unseal.
    iIntros "H" (tu' Hsub) "#M". iIntros (ty' Hty K Φ) "HK".
    have Hel : array_elem aty = Some ety by destruct aty; simpl in Harr; try contradiction; subst.
    have Her : erase_qualifiers ty' = Tarray (erase_qualifiers ety) sz
      by rewrite -(erase_qualifiers_equiv _ _ Hty).
    destruct (scalar_type ety) as [[ety0 c]|] eqn:Hs;
      last by iApply mwp_loop; rewrite /= Hel Her Hs.
    have [He [_ Hshape]] := scalar_type_erase _ _ _ Hs.
    destruct (nonptr_prim_type ety0) eqn:Hnp;
      last by iApply mwp_loop; move: Hnp; rewrite /= Hel Her Hs Hd -He bool_decide_true //= => ->.
    iApply mwp_assume_em.
    { by move: Hnp; rewrite /= Hel Her Hs Hd -He bool_decide_true //= => ->. }
    iIntros "!> %Htp". iApply mwp_claim_array; first done.
    iIntros "!> #T E".
    iDestruct (has_type_prop_has_type_noptr d ety0 ltac:(by rewrite Hnp) with "[//]") as "#Ht".
    iApply (fill_sound with "Ht E"). iIntros "E".
    iApply ("HK" with "[] [H E]"); first by iApply array_reference_to.
    have Hc : c = q_const (take_qualifiers ety).
    { rewrite take_qualifiers_decompose_type. by have [_ ->] := scalar_type_some _ _ _ Hs. }
    have Hsz : is_Some (size_of σ ety0).
    { destruct ety0 => //=; try by eexists.
      exfalso. apply: (get_default_not_enum _ _ _ Hd). by rewrite -He. }
    rewrite -He -Hc _at_type_ptrR. iApply ("H" with "T").
    iApply (arrayR_from_elems with "Ht [] E"); [done|exact: get_default_not_raw|].
    iApply strict_valid_valid. by iApply type_ptr_strict_valid.
  Qed.

  (** The rule for [Einitlist] of a class type. The machine checks first
      that the type of the initializer is an array type ([plan_init]); for
      a class type it loops. *)
  Lemma wp_init_initlist_struct_sound : RULE (@wp_init_initlist_struct).
  Proof.
    intros tu ρ cls base cv es ty Q Hd. rewrite wp_init_unseal.
    iIntros "_" (tu' Hsub) "_". iIntros (ty' Hty K Φ) "_".
    have Hel : array_elem ty = None by destruct ty.
    by iApply mwp_loop; rewrite /= Hel.
  Qed.

  (** ** Declarations *)

  (** The default initialization of the elements ([default_initialize_array]). *)
  Lemma default_init_elems tu ety ety0 p l (B : mpred) :
    scalar_type ety = Some (ety0, false) ->
    foldr (fun i PP => default_initialize tu ety (p .[ ety0 ! Z.of_N i ])
                         (fun free' => interp tu free' PP)) B l -∗
    ELEMS ety0 p l -∗ |={⊤}=> B.
  Proof.
    move=> Hs. elim: l => [|i l IH] /=; iIntros "H E"; first done.
    iDestruct "E" as "[Ei E]".
    iMod (default_initialize_sound with "H Ei") as "H"; first done.
    iMod (interp_elim_id with "H") as "H". iApply (IH with "H E").
  Qed.

  (** The declaration of a local array of scalars ([wp_decl_var] and
      [plan_decl]). *)
  Lemma decl_array_sound tu tu' ρ x qty init ety0 c sz k K Φ :
    sub_module tu tu' ->
    scalar_type qty = None -> array_scalar qty = Some (ety0, c, sz) ->
    denoteModule tu' -∗ wp_decl tu ρ (Dvar x qty init) k -∗
    (∀ ρ' free, k ρ' free -∗ WPm (Fret (Renv ρ' free), K) Φ) -∗
    WPm (Fdecl tu' ρ (Dvar x qty init), K) Φ.
  Proof.
    iIntros (Hsub Hs Ha) "#M H HK". rewrite /=.
    destruct init as [e|].
    - iApply mwp_alloc_array; first by rewrite /= Hs Ha. iIntros "!>" (p).
      iSpecialize ("H" $! p).
      iApply (initialize_sound with "M H []"); first done.
      { iIntros (ty' c' Hst'). by rewrite Hs in Hst'. }
      iIntros (free) "H". wp_tau.
      iApply (interp_sound with "M H"); first done.
      iIntros "H". wp_tau. by iApply "HK".
    - destruct c; first by iApply mwp_loop; rewrite /= Hs Ha.
      iApply mwp_alloc_array; first by rewrite /= Hs Ha. iIntros "!>" (p).
      iSpecialize ("H" $! p).
      iApply mwp_claim_array; first done. iIntros "!> #T E".
      move: Ha. destruct qty => //= Ha.
      destruct (scalar_type qty) as [[ety1 c1]|] eqn:He => //.
      case_bool_decide as Hsz => //. simplify_eq.
      have [_ [Hh _]] := scalar_type_erase _ _ _ He.
      rewrite default_initialize_unfold /= bool_decide_true //.
      rewrite default_initialize_array.unlock Hh.
      iMod (default_init_elems with "H E") as "H"; first done.
      rewrite _at_type_ptrR. iMod ("H" with "T") as "H".
      iMod (interp_elim_id with "H") as "H". by iApply "HK".
  Qed.
End with_cpp.
