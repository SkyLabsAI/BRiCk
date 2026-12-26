(*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)

(** * Soundness of the rules for references and temporaries

The machine supports these forms:

- A reference ([ref_type]: [Tref t] or [Trv_ref t]) is a mutable object of
  type [Tref (erase_qualifiers t)] that holds the pointer to the referenced
  object ([wp_initialize]). The initialization ([Finitref]) evaluates the
  initializer as a glvalue, checks that the location is a valid reference
  ([mem_ref]: the binding to an invalid location has no step), then stores
  the location. A reference variable, parameter or result uses it.
- A temporary of scalar type ([Ematerialize_temp]): the allocation, the
  initialization, then the location. The destruction of the temporary is in
  the temporaries of the result. *)

Require Import skylabs.iris.extra.proofmode.proofmode.
Require Import skylabs.iris.extra.bi.errors.

Require Import skylabs.lang.cpp.logic.
Require Import skylabs.lang.cpp.model.opsem.sound_base.
Require Import skylabs.lang.cpp.model.opsem.aux_sound.
Require Import skylabs.lang.cpp.model.opsem.array_sound.

Module Type ref_sound_F (Import Mem : OPSEM_MEM) (Import Env : OPSEM_ENV Mem)
    (Import aux_sound : aux_sound_F Mem Env)
    (Import array_sound : array_sound_F Mem Env aux_sound).
Import Env.WPE Env.const Env.builtins Env.cptr Env.destroy Env.initializers Env.call Env.func Env.atomics Env.E Env.S Env.E__newdelete Env.E__bitfield.

#[local] Set Printing Coercions.
#[local] Open Scope free_scope.

Section ref_typed.
  Context {thread_info : biIndex} {Σ : gFunctors} {CL : cpp_logic thread_info Σ}.
  Context {σ : genv}.

  (**
  TODO(discrepancy): the initialization of a reference ([wp_initialize] for
  [Tref] and [Trv_ref]) gives [p |-> primR (Tref ty) q (Vref r)] to its
  continuation. [primR] contains [has_type (Vref r) (Tref ty)]. The
  initializer gives only [reference_to ty r] ([wp_lval_well_typed]), and
  BRiCk has only the converse direction ([has_type_ref']). The receive steps
  of calls ([lval_receive], [xval_receive]) and the loads of references
  ([read_decl]) use the same [primR]. Thus no rule that binds a reference is
  provable. The smallest fix to BRiCk: make [has_type_ref'] and
  [has_type_rv_ref'] equivalences:
  [has_type (Vref p) (Tref ty) -|- reference_to ty p]. The model
  [model/simple_pred.v] satisfies them: there, both sides are
  [p <> nullptr], the alignment, [valid_ptr p] and (for a type that is not a
  zero-sized array) [strict_valid_ptr p].
  *)
  Lemma reference_to_has_type_ref ty p : reference_to ty p ⊢ has_type (Vref p) (Tref ty).
  Proof.
  Admitted.
End ref_typed.

Section with_cpp.
  Context {thread_info : biIndex} {Σ : gFunctors} {CL : cpp_logic thread_info Σ}.
  Context {σ : genv}.


  (** The statement of the axiom [ax] of BRiCk. *)
  #[local] Notation RULE ax :=
    ltac:(let T := type of (ax thread_info Σ CL σ) in exact T) (only parsing).

  (** ** The initialization of a reference *)

  (** The type [Tref t] ([rv = false]) or [Trv_ref t] ([rv = true]). *)
  Definition ref_of (t : type) (rv : bool) : type := if rv then Trv_ref t else Tref t.

  Lemma ref_type_some qty t rv : ref_type qty = Some (t, rv) -> qty = ref_of t rv.
  Proof using Type. by destruct qty => //= -[<- <-]. Qed.

  (** The machine stores the location of the initializer ([KFinit_ref]). *)
  Lemma bind_ref_sound t (p p' : ptr) free (Q : epred) K Φ :
    reference_to t p' -∗
    p |-> tptstoR (Tref (erase_qualifiers t)) (cQp.mut 1) Vundef -∗
    (p |-> primR (Tref (erase_qualifiers t)) (cQp.mut 1) (Vref p') -∗ Q) -∗
    (Q -∗ WPm (Fret (Rtemps free), K) Φ) -∗
    WPm (Fret (Rloc p' free), KFinit_ref (erase_qualifiers t) p :: K) Φ.
  Proof.
    iIntros "#R Hp Hw HK".
    iAssert (reference_to (erase_qualifiers t) p') as "#R'".
    { by rewrite -reference_to_erase. }
    iDestruct (reference_to_has_type_ref with "R'") as "#T".
    iApply (mwp_mem _ _ (Fret (Rval (Vptr p') free),
                         KFinit_store (Tref (erase_qualifiers t)) false p :: K)); first done.
    iSplit.
    { iIntros (m) "Hm". iDestruct (mem_interp_ref with "Hm R'") as %Hm.
      iPureIntro. split; first done. by move=> c' [_ ->]. }
    iNext.
    iApply (mwp_store _ _ _ _ _ _ _ (Vptr p') with "T Hp"); [done|constructor|].
    iIntros "!> Hp". iApply "HK". iApply "Hw".
    rewrite _at_primR. iSplit; first done. iSplit; first done.
    rewrite _at_tptsto_fuzzyR. iExists (Vptr p'). iSplit; first by iPureIntro; constructor.
    done.
  Qed.

  Lemma initref_sound tu tu' ρ t rv p e Q K Φ :
    sub_module tu tu' ->
    denoteModule tu' -∗
    wp_initialize tu ρ (ref_of t rv) p e Q -∗
    p |-> tptstoR (Tref (erase_qualifiers t)) (cQp.mut 1) Vundef -∗
    (∀ free, Q free -∗ WPm (Fret (Rtemps free), K) Φ) -∗
    WPm (Finitref tu' ρ t rv p e, K) Φ.
  Proof.
    iIntros (Hsub) "#M H Hp HK".
    destruct (ty_eq (type_of e) t) eqn:Hty; last first.
    { iApply mwp_loop. by rewrite /= /plan_initref Hty. }
    iAssert (∀ p' free, reference_to (type_of e) p' -∗
               (p |-> primR (Tref (erase_qualifiers t)) (cQp.mut 1) (Vref p') -∗ Q free) -∗
               WPm (Fret (Rloc p' free), KFinit_ref (erase_qualifiers t) p :: K) Φ)%I
      with "[Hp HK]" as "Hbind".
    { iIntros (p' free) "R Hw".
      iApply (bind_ref_sound with "[R] Hp Hw HK").
      by rewrite (reference_to_ty_eq _ _ _ (Is_true_true_2 _ Hty)). }
    rewrite /wp_initialize qual_norm_decompose_type /ref_of.
    destruct rv; rewrite /= wp_initialize_unqualified_elim /=.
    - iApply mwp_tau; first by rewrite /= /plan_initref Hty. iNext.
      rewrite wp_xval_unseal. iApply ("H" $! tu' with "[//] M").
      iIntros (p' free) "R H". iApply ("Hbind" with "R H").
    - rewrite /wp_glval. destruct (valcat_of e) eqn:Hvc.
      2: by iApply mwp_loop; rewrite /= /plan_initref Hty /glval_cat Hvc.
      all: iApply mwp_tau; first by rewrite /= /plan_initref Hty /glval_cat Hvc.
      all: iNext; rewrite ?wp_lval_unseal ?wp_xval_unseal.
      all: iApply ("H" $! tu' with "[//] M"); iIntros (p' free) "R H".
      all: iApply ("Hbind" with "R H").
  Qed.

  (** ** Declarations, arguments and results of reference type *)

  (** The declaration of a reference ([wp_decl_var] and [plan_decl_ref]),
      and the other declarations that are not scalars, arrays of scalars or
      class objects (the machine loops on them). *)
  Lemma decl_ref_sound tu tu' ρ x qty init k K Φ :
    sub_module tu tu' ->
    scalar_type qty = None -> array_scalar qty = None ->
    (if (decompose_type qty).2 is Tnamed _ then False else True) ->
    denoteModule tu' -∗ wp_decl tu ρ (Dvar x qty init) k -∗
    (∀ ρ' free, k ρ' free -∗ WPm (Fret (Renv ρ' free), K) Φ) -∗
    WPm (Fdecl tu' ρ (Dvar x qty init), K) Φ.
  Proof.
    iIntros (Hsub Hs Ha Hnc) "#M H HK".
    have Hp : forall K', plan σ (Fdecl tu' ρ (Dvar x qty init), K') =
                         plan_decl_ref tu' ρ x qty init K'.
    { move=> K'. rewrite /= Hs Ha. move: Hnc.
      by case: (decompose_type qty) => [cv []]. }
    rewrite /=.
    destruct (ref_type qty) as [[t rv]|] eqn:Hr; last first.
    { iApply mwp_loop. by rewrite Hp /plan_decl_ref Hr. }
    destruct init as [e|]; last by iApply mwp_loop; rewrite Hp /plan_decl_ref Hr.
    iApply mwp_alloc; first by rewrite Hp /plan_decl_ref Hr.
    iIntros "!>" (p) "Hp". iSpecialize ("H" $! p).
    rewrite (ref_type_some _ _ _ Hr).
    iApply (initref_sound with "M H Hp"); first done.
    iIntros (free) "H". wp_tau.
    iApply (interp_sound with "M H"); first done.
    iIntros "H". wp_tau. by iApply "HK".
  Qed.

  (** An argument for a parameter of reference type ([wp_arg]). *)
  Lemma arg_ref_sound tu tu' ρ ty e (Q : ptr -> FreeTemps.t -> epred) K Φ :
    sub_module tu tu' -> scalar_type ty = None -> ref_type ty <> None ->
    denoteModule tu' -∗
    (Forall p, wp_initialize tu ρ ty p e (fun free =>
       Q p (if is_trivially_destructible tu ty then free
            else (FreeTemps.delete None ty p >*> free)))) -∗
    (∀ p free, Q p free -∗ WPm (Fret (Rloc p free), K) Φ) -∗
    WPm (Farg tu' ρ (CIarg ty e), K) Φ.
  Proof.
    iIntros (Hsub Hs Hr0) "#M H HK".
    destruct (ref_type ty) as [[t rv]|] eqn:Hr; last done.
    have Ht := ref_type_some _ _ _ Hr. subst ty.
    iApply mwp_alloc; first by destruct rv. iIntros "!>" (p) "Hp". iSpecialize ("H" $! p).
    iApply (initref_sound with "M H Hp"); first done.
    iIntros (free) "Q". wp_tau.
    have -> : is_trivially_destructible tu (ref_of t rv) = true by destruct rv.
    by iApply "HK".
  Qed.

  (** <<return e;>> with a result of reference type or of type <<void>>
      ([wp_return] and [plan_return_other]). *)
  (** A result of class type ([plan_return_class]): the machine initializes
      the object at the location that the caller gives ([ret_slot]). *)
  Lemma return_class_sound tu tu' ρ rty e c (Q : ptr -> epred) K Φ :
    sub_module tu tu' -> scalar_type rty = None ->
    plan σ c = plan_return_class tu' ρ rty e K ->
    denoteModule tu' -∗
    (Forall p, wp_initialize tu ρ rty p e (fun frees => interp tu frees (Q p))) -∗
    (∀ p free, interp tu free (Q p) -∗ WPm (Fret (Rtemps free), KFreturn tu' p :: K) Φ) -∗
    WPm c Φ.
  Proof.
    iIntros (Hsub Hs Hp) "#M H Hret". move: Hp. rewrite /plan_return_class.
    destruct (decompose_type rty) as [cv t]; destruct t; try by move=> Hp; iApply mwp_loop.
    destruct (ret_slot K) as [p|]; move=> Hp; last by iApply mwp_loop.
    iApply mwp_tau; first exact: Hp. iNext. iSpecialize ("H" $! p).
    iApply (initialize_sound with "M H"); first done.
    { iIntros (ty c' Hs'). by rewrite Hs in Hs'. }
    iIntros (free) "H". by iApply "Hret".
  Qed.

  Lemma return_other_sound tu tu' ρ e (Q : Kpred) K Φ :
    sub_module tu tu' -> scalar_type (get_return_type ρ) = None ->
    let e' := match e with Eandclean e => e | e => e end in
    denoteModule tu' -∗
    (Forall p, wp_initialize tu ρ (get_return_type ρ) p e'
                 (fun frees => interp tu frees (|> Q (ReturnVal p)))) -∗
    (∀ rt, [| may_exit (Sreturn (Some e)) rt |] -∗ Q rt -∗ WPm (Fret (Rstmt rt), K) Φ) -∗
    WPm (Fexec tu' ρ (Sreturn (Some e)), K) Φ.
  Proof.
    intros Hsub Hs e'. iIntros "#M H HK".
    have Hp : plan σ (Fexec tu' ρ (Sreturn (Some e)), K) =
              plan_return_other tu' ρ (get_return_type ρ) e' K by rewrite /= Hs.
    clearbody e'.
    rewrite /plan_return_other in Hp.
    iAssert (∀ p free, interp tu free (|> Q (ReturnVal p)) -∗
               WPm (Fret (Rtemps free), KFreturn tu' p :: K) Φ)%I with "[HK]" as "Hret".
    { iIntros (p free) "H". wp_tau. iApply (interp_sound with "M H"); first done.
      iIntros "Q". wp_tau. iApply ("HK" with "[%] Q"). by exists p. }
    destruct (ref_type (get_return_type ρ)) as [[t rv]|] eqn:Hr.
    - iApply mwp_alloc; first exact: Hp. iIntros "!>" (p) "Hp". iSpecialize ("H" $! p).
      rewrite (ref_type_some _ _ _ Hr).
      iApply (initref_sound with "M H Hp"); first done.
      iIntros (free) "H". by iApply "Hret".
    - destruct (decide (get_return_type ρ = Tvoid)) as [Hv|Hv]; last first.
      { iApply (return_class_sound with "M H Hret"); [done|done|].
        rewrite Hp. by destruct (get_return_type ρ). }
      rewrite Hv in Hp |- *.
      iApply mwp_alloc; first exact: Hp. iIntros "!>" (p) "Hp". iSpecialize ("H" $! p).
      rewrite /wp_initialize qual_norm_decompose_type /= wp_initialize_unqualified_elim /=.
      rewrite wp_operand_unseal. iApply ("H" $! tu' with "[//] M").
      iIntros (v free) "_ [-> Hw]". iIntros (w _). wp_tau.
      iApply "Hret". iApply "Hw".
      rewrite _at_primR _at_tptsto_fuzzyR. iSplit; first done. iSplit.
      { iApply has_type_prop_has_type_noptr; [exact I|].
        iPureIntro. by apply has_type_prop_void. }
      iExists Vundef; iSplit; first done. done.
  Qed.

  (** ** Temporaries *)

  (** A temporary of scalar type or of class type ([plan_temp]). *)
  Lemma temp_sound tu tu' ρ e c (Q : ptr -> FreeTemps.t -> epred) K Φ :
    sub_module tu tu' -> plan σ c = plan_temp tu' ρ e K ->
    denoteModule tu' -∗
    (Forall a : ptr, wp_initialize tu ρ (type_of e) a e
        (fun frees => Q a (FreeTemps.delete None (type_of e) a >*> frees))) -∗
    (∀ p free, reference_to (type_of e) p -∗ Q p free -∗ WPm (Fret (Rloc p free), K) Φ) -∗
    WPm c Φ.
  Proof.
    iIntros (Hsub Hp) "#M H HK". rewrite /plan_temp in Hp.
    destruct (scalar_type (type_of e)) as [[ty c']|] eqn:Hs.
    2:{ (* A temporary of class type. *)
      destruct (decompose_type (type_of e)) as [cv t] eqn:Hd.
      destruct t; try by iApply mwp_loop.
      iApply mwp_alloc_obj; first exact: Hp. iIntros "!>" (a). iSpecialize ("H" $! a).
      iApply (initialize_class_sound with "M H"); [done|exact: Hd|].
      iIntros (free) "R Q". wp_tau. by iApply ("HK" with "R Q"). }
    have [Hty _] := scalar_type_erase _ _ _ Hs.
    iApply mwp_alloc; first exact: Hp. iIntros "!>" (a) "Ha".
    iDestruct (observe (reference_to ty a) with "Ha") as "#R".
    iSpecialize ("H" $! a).
    iApply (initialize_sound with "M H [Ha]"); first done.
    { iIntros (ty' c'' Hs'). rewrite Hs in Hs'. by case: Hs' => <- _. }
    iIntros (free) "Q". wp_tau. iApply ("HK" with "[] Q").
    subst ty. by rewrite -reference_to_erase.
  Qed.

  Lemma wp_lval_temp : RULE (@E_rules.wp_lval_temp).
  Proof.
    intros tu ρ e Q. rewrite wp_lval_unseal.
    iIntros "H" (tu' Hsub) "#M". iIntros (K Φ) "HK".
    destruct (static_ok VCl (Ematerialize_temp e Lvalue)) eqn:Hok;
      last by iApply mwp_loop; rewrite /= Hok.
    have Hty : ty_eq (type_of (Ematerialize_temp e Lvalue)) (type_of e)
      by apply Is_true_true_2; move: Hok; rewrite /static_ok.
    iApply (temp_sound with "M H"); [done|by rewrite /= Hok|].
    iIntros (p free) "R Q". iApply ("HK" with "[R] Q").
    by rewrite (reference_to_ty_eq _ _ _ Hty).
  Qed.

  Lemma wp_xval_temp : RULE (@E_rules.wp_xval_temp).
  Proof.
    intros tu ρ e Q. rewrite wp_xval_unseal.
    iIntros "H" (tu' Hsub) "#M". iIntros (K Φ) "HK".
    destruct (static_ok VCx (Ematerialize_temp e Xvalue)) eqn:Hok;
      last by iApply mwp_loop; rewrite /= Hok.
    have Hty : ty_eq (type_of (Ematerialize_temp e Xvalue)) (type_of e)
      by apply Is_true_true_2; move: Hok; rewrite /static_ok.
    iApply (temp_sound with "M H"); [done|by rewrite /= Hok|].
    iIntros (p free) "R Q". iApply ("HK" with "[R] Q").
    by rewrite (reference_to_ty_eq _ _ _ Hty).
  Qed.
End with_cpp.

End ref_sound_F.
