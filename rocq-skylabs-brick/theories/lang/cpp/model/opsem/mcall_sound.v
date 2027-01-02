(*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)

(** * Soundness of the rules for methods, member calls and [this]

The callee side: the rule [_at_method_atR_ok] of [compile.v]. The machine runs the
methods with a user-defined body ([enter_code]). The first argument is the
object pointer. The region of the body has it as [this], as in
[wp_method].

The caller side: the rules for [Emember_call] with a direct dispatch
([dispatch Direct]). The machine evaluates the object, then the arguments, in
the order of [wp_mcall] ([OOCall]: the object first, then the arguments in
any order). The machine then checks that the object pointer is a valid
reference to an object of the class ([KFthis]): a call through an invalid
pointer is undefined behavior. Then it calls the code at [_global fn] with
the object pointer as the first argument. The virtual dispatch and the
static dispatch are in [virt_sound.v]. *)

Require Import skylabs.iris.extra.proofmode.proofmode.
Require Import skylabs.iris.extra.bi.errors.

Require Import skylabs.lang.cpp.logic.
Require Import skylabs.lang.cpp.compile.
Require Import skylabs.lang.cpp.model.opsem.sound_base.
Require Import skylabs.lang.cpp.model.opsem.aux_sound.
Require Import skylabs.lang.cpp.model.opsem.call_sound.
Require Import skylabs.lang.cpp.model.opsem.func_sound.
Require Import skylabs.lang.cpp.model.opsem.virt_sound.
(* For the module types of the parameters of the functor. *)
Require Import skylabs.lang.cpp.model.opsem.array_sound.
Require Import skylabs.lang.cpp.model.opsem.ref_sound.

Module Type mcall_sound_F (Import Mem : OPSEM_MEM) (Import Env : OPSEM_ENV Mem)
    (Import Core : SOUND_CORE Mem Env)
    (Import func_sound : func_sound_F Mem Env)
    (Import virt_sound : virt_sound_F Mem Env Core).
Import Env.WPE Env.const Env.builtins Env.cptr Env.destroy Env.initializers Env.call Env.func Env.atomics Env.E Env.S Env.E__newdelete Env.E__bitfield.

#[local] Set Printing Coercions.

Section with_cpp.
  Context {thread_info : biIndex} {Σ : gFunctors} {CL : cpp_logic thread_info Σ}.
  Context {σ : genv}.


  (** The statement of the axiom [ax] of BRiCk. *)
  #[local] Notation RULE ax :=
    ltac:(let T := type of (ax thread_info Σ CL σ) in exact T) (only parsing).

  (** ** The callee side *)

  Lemma _at_method_atR_ok tu :
    tu ⊧ σ -> forall (m : Method) (p : ptr),
    p |-> method_atR m ⊢ ∀ ls Q, wp_method tu m ls Q -∗ wp_fptr (type_of_value (Omethod m)) p ls Q.
  Proof.
    intros Hmod m p. iIntros "#C" (ls Q) "W". rewrite wp_fptr_unseal /wp_fptr_m.
    iModIntro. iSplit.
    { iPureIntro. rewrite /type_of_value /=. by eexists (m_cc m), (m_arity m), _, _. }
    iIntros (K Φ) "HK". rewrite wp_method.unlock.
    destruct (m_body m) as [b|] eqn:Hbody; last by iDestruct (ERROR_elim with "W") as "[]".
    iApply (mwp_call _ _ _ (Omethod m)); [done|by rewrite /= Hbody|].
    iSplit; first by iIntros (m0) "Hm"; iApply (mem_interp_method_at with "Hm C"); rewrite Hbody.
    rewrite /enter_code Hbody.
    destruct b as [|body|body]; try by iIntros "!> _"; iApply mwp_loop.
    destruct (m_arity m) eqn:Har; last by iIntros "!> _"; iApply mwp_loop.
    destruct ls as [|thisp ls]; first by iDestruct (ERROR_elim with "W") as "[]".
    iIntros "!> #M".
    rewrite with_nonnull_args_elim.
    iApply (bind_sound with "W"). iIntros (ρ consts) "W". rewrite app_nil_r.
    wp_tau. rewrite wp_unseal.
    iApply ("W" $! (genv_tu σ) with "[%] M"); first exact: genv_compat_submodule.
    iIntros (rt _) "Q". rewrite /Kcleanup /Kat_exit /=. wp_tau.
    rewrite -(app_nil_r (rev consts)). iApply (mutables_sound with "Q").
    iIntros "Q". wp_tau. rewrite Kreturn_attrs_elim /Kreturn /=.
    iAssert (∀ pr, (|={⊤}=> ▷ Q pr) -∗
      WPm (Fret Rdone, KFcallee (m_return m) (ReturnVal pr) :: K) Φ)%I with "[HK]" as "Hret".
    { iIntros (pr) ">Q". wp_tau. by iApply "HK". }
    destruct rt; simpl; try done; try by iApply "Hret".
    (* The machine does not copy the result object: the case of
       [pass_copy] without a copy. *)
    all: try by iApply "Hret"; iApply (pass_copy_elim with "Q").
    all: destruct (drop_qualifiers (m_return m)) eqn:Hret;
      try by iDestruct (ERROR_elim with "Q") as "[]".
    all: destruct (q_const (take_qualifiers (m_return m))) eqn:Hc;
      first by iApply mwp_loop; rewrite /= Hret Hc.
    all: iApply mwp_alloc; first by rewrite /= Hret Hc.
    all: iIntros "!>" (pr) "Hp"; iApply "Hret"; iApply "Q".
    all: rewrite primR.unlock initializedR.unlock !_at_sep _at_only_provable _at_pureR
           _at_tptsto_fuzzyR.
    all: iSplit; first done.
    all: iSplit; first by iApply has_type_prop_has_type_noptr; [done|iPureIntro; apply has_type_prop_void].
    all: iExists Vundef; iSplit; first done.
    all: done.
  Qed.

  (** ** [this] *)

  (** The rule [wp_operand_this], with [has_type] of the pointer in place of
      [valid_ptr]. *)
  Lemma wp_operand_this_typed_sound tu ρ ty Q :
    has_type (Vptr (_this ρ)) ty ** Q (Vptr (_this ρ)) FreeTemps.id
    ⊢ wp_operand tu ρ (Ethis ty) Q.
  Proof.
    rewrite wp_operand_unseal. iIntros "[#T Q]" (tu' Hsub) "#M". iIntros (K Φ) "HK".
    destruct (static_ok VCo (Ethis ty)) eqn:Hok; last by iApply mwp_loop; rewrite /= Hok.
    have Hty : ty_eq (type_of (Ethis ty)) ty by apply Is_true_true.
    iApply mwp_tau; first by rewrite /= Hok. iNext.
    iApply ("HK" with "[] Q"); first by rewrite (has_type_ty_eq _ _ _ Hty).
    iPureIntro. constructor.
  Qed.

  (**
  TODO(discrepancy): [wp_operand_this] gives only [valid_ptr (_this ρ)]. The
  model of [wp_operand] ([wp_operand_well_typed]) gives
  [has_type (Vptr (_this ρ)) ty] to the postcondition. For a pointer type,
  [has_type_ptr'] needs also the alignment ([aligned_ptr_ty]), and for other
  types [has_type] of a pointer is false. The region does not carry a fact
  about [this]: [wp_method] binds it without a premise. Thus the rule is not
  provable. The smallest fix to BRiCk: [has_type (Vptr (_this ρ)) ty] in
  place of [valid_ptr (_this ρ)] (it implies [valid_ptr] by [has_type_ptr']).
  [wp_operand_this_typed_sound] proves the rule with this fix.
  *)
  Lemma wp_operand_this : RULE (@E_rules.wp_operand_this).
  Proof.
  Admitted.

  (** ** Member calls: the caller side *)

  (** The member call with a direct dispatch ([plan_mcall]): the object and
      the arguments, the call step, then the immediate destructions. The
      stack then receives the result object. *)
  Lemma wp_mcall_direct_sound tu tu' ρ c vc eo arrow fn this_ty fty obj es rty
      (Q : ptr -> FreeTemps.t -> epred) K Φ :
    sub_module tu tu' ->
    plan σ c = plan_mcall vc tu' ρ eo arrow obj (_global fn) this_ty
                 (normalize_type fty) es rty K ->
    denoteModule tu' -∗
    wp_mcall tu ρ arrow (dispatch Direct fty fn this_ty) eo obj fty es Q -∗
    (∀ r free, Q r free -∗ WPm (Fret (Robj r), KFrecv vc rty free :: K) Φ) -∗
    WPm c Φ.
  Proof.
    iIntros (Hsub Hp) "#M H HK".
    iDestruct (denoteModule_weaken with "M") as "#Mtu"; first done.
    iDestruct (observe [| tu ⊧ σ |] with "Mtu") as %Hmod.
    rewrite /wp_mcall. iSpecialize ("H" with "[//]").
    rewrite /plan_mcall in Hp.
    destruct (as_function (normalize_type fty)) as [ft|] eqn:Haf;
      last by iDestruct "H" as %[].
    have -> : args_for <$> Some ft = Some (args_for ft) by [].
    destruct (ft_arity ft) eqn:Har; last by iApply mwp_loop; rewrite Hp.
    destruct (bool_decide _ && _) eqn:Hg; last by iApply mwp_loop; rewrite Hp.
    move: Hg => /andb_prop [/bool_decide_eq_true Hlen Hsc].
    iApply mwp_tau; first exact: Hp. iNext.
    rewrite /args_for Har wp_args_definite //.
    destruct eo.
    3: iApply (eval_items_rl_sound with "M H"); [done| |].
    1,2: iApply (eval_items_sound with "M H"); [done|done|done| |].
    all: try by rewrite /= map_map; f_equal; apply map_ext => -[t e].
    all: iIntros (acc) "H".
    (* The machine passes the argument objects: [pass_copies] without a copy. *)
    all: destruct (acc_insert acc nil) as [|this ps] eqn:Hres; simpl; iDestruct (pass_copies_elim with "H") as "H";
      first by iDestruct "H" as "[]".
    all: iApply mwp_tau; first by rewrite /= Hres.
    all: iNext; rewrite /dispatch /wp_mfptr wp_fptr_unseal; iApply (wp_fptr_m_elim with "H").
    all: iIntros (r) "H"; wp_tau.
    all: rewrite (early_destroy_scalar _ tu') //.
    all: iApply (interp_sound with "M H"); first done.
    all: iIntros "Q"; wp_tau; by iApply "HK".
  Qed.

  (** The plan of a member call with a direct dispatch. *)
  Lemma plan_emcall_direct tu tu' ρ vc arrow fn fty obj es vk cv nm K :
    sub_module tu tu' ->
    arrow_aggregate_type arrow (decltype_of_expr obj) = Some (vk, cv, nm) ->
    plan σ (Feval vc tu' ρ (Emember_call arrow (inl (fn, Direct, fty)) obj es), K) =
    plan_mcall vc tu' ρ (evaluation_order.order_of (language_version tu) OOCall)
      arrow obj (_global fn) (tqualified cv (Tnamed nm)) (normalize_type fty) es
      (type_of (Emember_call arrow (inl (fn, Direct, fty)) obj es)) K.
  Proof.
    move=> Hsub Hagg. rewrite -(call_language_version_sub _ _ Hsub).
    by destruct vc; rewrite /= /plan_emcall Hagg.
  Qed.

  (** A member call with each dispatch kind. *)
  Lemma wp_emcall_sound tu tu' ρ vc arrow ct fn fty obj es vk cv nm
      (Q : ptr -> FreeTemps.t -> epred) K Φ :
    sub_module tu tu' ->
    arrow_aggregate_type arrow (decltype_of_expr obj) = Some (vk, cv, nm) ->
    receiver_shape_of ct obj = RPlain ->
    denoteModule tu' -∗
    wp_mcall tu ρ arrow (dispatch ct fty fn (tqualified cv (Tnamed nm)))
      (evaluation_order.order_of (language_version tu) OOCall) obj fty es Q -∗
    (∀ r free, Q r free -∗
       WPm (Fret (Robj r),
            KFrecv vc (type_of (Emember_call arrow (inl (fn, ct, fty)) obj es)) free :: K) Φ) -∗
    WPm (Feval vc tu' ρ (Emember_call arrow (inl (fn, ct, fty)) obj es), K) Φ.
  Proof.
    iIntros (Hsub Hagg Hrs) "#M H HK". destruct ct.
    - by iApply (wp_emcall_virtual_sound with "M H HK").
    - iApply (wp_mcall_direct_sound with "M H HK"); [done|exact: plan_emcall_direct].
    - by iApply (wp_emcall_static_sound with "M H HK").
  Qed.

  Lemma wp_lval_member_call : RULE (@E_rules.wp_lval_member_call).
  Proof.
    intros tu ρ arrow ct fty f obj es vc cv nm Q Hagg _ Hrs. rewrite wp_lval_unseal.
    iIntros "H" (tu' Hsub) "#M". iIntros (K Φ) "HK".
    iApply (wp_emcall_sound with "M H"); [done|exact: Hagg|exact: Hrs|].
    iIntros (r free) "H". iDestruct "H" as (p) "[R Q]".
    iApply (glval_receive_sound with "R"); first by left.
    iIntros "Ref". iApply ("HK" with "Ref Q").
  Qed.

  Lemma wp_xval_member_call : RULE (@E_rules.wp_xval_member_call).
  Proof.
    intros tu ρ arrow ct fty f obj es vc cv nm Q Hagg _ Hrs. rewrite wp_xval_unseal.
    iIntros "H" (tu' Hsub) "#M". iIntros (K Φ) "HK".
    iApply (wp_emcall_sound with "M H"); [done|exact: Hagg|exact: Hrs|].
    iIntros (r free) "H". iDestruct "H" as (p) "[R Q]".
    iApply (glval_receive_sound with "R"); first by right.
    iIntros "Ref". iApply ("HK" with "Ref Q").
  Qed.

  (** The rule [wp_operand_member_call], with a receive step that also gives
      [has_type v ty]. *)
  Lemma wp_operand_member_call_typed_sound tu ρ arrow ct fty f obj es vc cv nm Q
      (ty := type_of (Emember_call arrow (inl (f, ct, fty)) obj es)) :
    arrow_aggregate_type arrow (decltype_of_expr obj) = Some (vc, cv, nm) ->
    receiver_shape_of ct obj = RPlain ->
    wp_mcall tu ρ arrow (dispatch ct fty f (tqualified cv (Tnamed nm)))
      (evaluation_order.order_of (language_version tu) OOCall) obj fty es
      (fun res free => operand_receive ty res (fun v => has_type v ty ** Q v free))
    ⊢ wp_operand tu ρ (Emember_call arrow (inl (f, ct, fty)) obj es) Q.
  Proof.
    move=> Hagg Hrs. rewrite wp_operand_unseal.
    iIntros "H" (tu' Hsub) "#M". iIntros (K Φ) "HK".
    iApply (wp_emcall_sound with "M H"); [done|exact: Hagg|exact: Hrs|].
    iIntros (r free) "H".
    iApply (operand_receive_sound with "H"). iIntros (v) "T Q". iApply ("HK" with "T Q").
  Qed.

  (**
  TODO(discrepancy): the same gap as [wp_operand_call] (D1, see
  [call_sound.v]): [operand_receive] gives only [tptsto_fuzzyR] for the result
  object, thus the value can be [Vundef], but the model of [wp_operand] gives
  [has_type v (type_of e)]. The smallest fix to BRiCk: [initializedR] in place
  of [tptsto_fuzzyR] in [operand_receive].
  [wp_operand_member_call_typed_sound] proves the rule with this fix.
  *)
  Lemma wp_operand_member_call : RULE (@E_rules.wp_operand_member_call).
  Proof.
  Admitted.

  (** The machine loops on the calls of [wp_lval_member_call_vbase],
      [wp_xval_member_call_vbase] and [wp_operand_member_call_vbase]
      ([wp_emcall_vbase_loop]). *)
  Lemma wp_lval_member_call_vbase : RULE (@E_rules.wp_lval_member_call_vbase).
  Proof.
    intros * Hagg _ Hrs. rewrite wp_lval_unseal.
    iIntros "_" (tu' Hsub) "_". iIntros (K Φ) "_".
    by iApply wp_emcall_vbase_loop.
  Qed.

  Lemma wp_xval_member_call_vbase : RULE (@E_rules.wp_xval_member_call_vbase).
  Proof.
    intros * Hagg _ Hrs. rewrite wp_xval_unseal.
    iIntros "_" (tu' Hsub) "_". iIntros (K Φ) "_".
    by iApply wp_emcall_vbase_loop.
  Qed.

  Lemma wp_operand_member_call_vbase : RULE (@E_rules.wp_operand_member_call_vbase).
  Proof.
    intros * Hagg _ Hrs. rewrite wp_operand_unseal.
    iIntros "_" (tu' Hsub) "_". iIntros (K Φ) "_".
    by iApply wp_emcall_vbase_loop.
  Qed.

  (**
  TODO(discrepancy): the machine does not model classes with virtual bases.
  [wp_operand_member_call_dtor_complete] destroys the complete object of
  such a class ([wp_destroy_vstruct]), but the machine calls the destructor
  as for [wp_operand_member_call], whose soundness is also admitted.
  *)
  Lemma wp_operand_member_call_dtor_complete : RULE (@E_rules.wp_operand_member_call_dtor_complete).
  Proof.
  Admitted.

  (** ** Operator calls *)

  (** The operator call ([wp_operator_call]) with an implementation by a
      function or by a method with a direct or a virtual dispatch. The
      machine loops on the static dispatch. *)
  Lemma wp_operator_call_sound tu tu' ρ vc oo oi es (Q : ptr -> FreeTemps.t -> epred) K Φ :
    sub_module tu tu' ->
    denoteModule tu' -∗
    wp_operator_call tu ρ oo oi es Q -∗
    (∀ r free, Q r free -∗
       WPm (Fret (Robj r), KFrecv vc (type_of (Eoperator_call oo oi es)) free :: K) Φ) -∗
    WPm (Feval vc tu' ρ (Eoperator_call oo oi es), K) Φ.
  Proof.
    iIntros (Hsub) "#M H HK".
    iDestruct (denoteModule_weaken with "M") as "#Mtu"; first done.
    iDestruct (observe [| tu ⊧ σ |] with "Mtu") as %Hmod.
    have Hp : plan σ (Feval vc tu' ρ (Eoperator_call oo oi es), K) =
              plan_opcall σ vc tu' ρ oo oi es (type_of (Eoperator_call oo oi es)) K
      by destruct vc.
    rewrite /plan_opcall (call_language_version_sub _ _ Hsub) in Hp.
    rewrite /wp_operator_call. iSpecialize ("H" with "[//]").
    destruct oi as [f fty|fn [] fty].
    - cbv zeta in Hp.
      destruct (as_function (normalize_type fty)) as [ft|] eqn:Haf;
        last by iDestruct "H" as %[].
      have -> : args_for <$> Some ft = Some (args_for ft) by [].
      destruct (ft_arity ft) eqn:Har; last by iApply mwp_loop; rewrite Hp.
      destruct (bool_decide _ && _ && _) eqn:Hg; last by iApply mwp_loop; rewrite Hp.
      move: Hg => /andb_prop [/andb_prop [/bool_decide_eq_true Hlen Hne] Hsc].
      have Hne' : map (fun '(t, e) => CIarg t e) (combine (ft_params ft) es) <> nil.
      { destruct es as [|e0 es0]; first by rewrite bool_decide_eq_true_2 in Hne.
        move: Hlen. by case: (ft_params ft). }
      iApply mwp_tau; first exact: Hp. iNext.
      rewrite /args_for Har wp_args_definite //.
      destruct (evaluation_order.order_of _ oo).
      3: iApply (eval_items_rl_sound with "M H"); [done| |].
      1,2: iApply (eval_items_sound with "M H"); [done|done|done| |].
      all: try by rewrite /= map_map; apply map_ext => -[t e].
      (* The machine passes the argument objects: [pass_copies] without a copy. *)
      all: iIntros (acc) "H"; simpl; iDestruct (pass_copies_elim with "H") as "H".
      all: iApply mwp_tau; first done.
      all: iNext; rewrite wp_fptr_unseal; iApply (wp_fptr_m_elim with "H").
      all: iIntros (r) "H"; wp_tau.
      all: rewrite (early_destroy_scalar _ tu') //.
      all: iApply (interp_sound with "M H"); first done.
      all: iIntros "Q"; wp_tau; by iApply "HK".
    - destruct es as [|eobj es]; first by iDestruct "H" as "[]".
      destruct (receiver_shape_of Virtual eobj) eqn:Hrs;
        [|by iApply mwp_loop; rewrite Hp..].
      by iApply (wp_opcall_virtual_sound with "M H"); rewrite ?Hp ?Hrs.
    - destruct es as [|eobj es]; first by iDestruct "H" as "[]".
      by iApply (wp_mcall_direct_sound with "M H").
    - by iApply mwp_loop; rewrite Hp.
  Qed.

  Lemma wp_lval_operator_call : RULE (@E_rules.wp_lval_operator_call).
  Proof.
    intros tu ρ oo oi es ty Q. rewrite wp_lval_unseal.
    iIntros "H" (tu' Hsub) "#M". iIntros (K Φ) "HK".
    iApply (wp_operator_call_sound with "M H"); first done.
    iIntros (r free) "H". iDestruct "H" as (p) "[R Q]".
    iApply (glval_receive_sound with "R"); first by left.
    iIntros "Ref". iApply ("HK" with "Ref Q").
  Qed.

  Lemma wp_xval_operator_call : RULE (@E_rules.wp_xval_operator_call).
  Proof.
    intros tu ρ oo oi es ty Q. rewrite wp_xval_unseal.
    iIntros "H" (tu' Hsub) "#M". iIntros (K Φ) "HK".
    iApply (wp_operator_call_sound with "M H"); first done.
    iIntros (r free) "H". iDestruct "H" as (p) "[R Q]".
    iApply (glval_receive_sound with "R"); first by right.
    iIntros "Ref". iApply ("HK" with "Ref Q").
  Qed.

  (** The rule [wp_operand_operator_call], with a receive step that also
      gives [has_type v ty]. *)
  Lemma wp_operand_operator_call_typed_sound tu ρ oo oi es Q
      (ty := type_of (Eoperator_call oo oi es)) :
    wp_operator_call tu ρ oo oi es
      (fun res free => operand_receive ty res (fun v => has_type v ty ** Q v free))
    ⊢ wp_operand tu ρ (Eoperator_call oo oi es) Q.
  Proof.
    rewrite wp_operand_unseal.
    iIntros "H" (tu' Hsub) "#M". iIntros (K Φ) "HK".
    iApply (wp_operator_call_sound with "M H"); first done.
    iIntros (r free) "H".
    iApply (operand_receive_sound with "H"). iIntros (v) "T Q". iApply ("HK" with "T Q").
  Qed.

  (**
  TODO(discrepancy): the same gap as [wp_operand_call] (D1, see
  [call_sound.v]). [wp_operand_operator_call_typed_sound] proves the rule
  with the fix ([initializedR] in [operand_receive]).
  *)
  Lemma wp_operand_operator_call : RULE (@E_rules.wp_operand_operator_call).
  Proof.
  Admitted.
End with_cpp.

End mcall_sound_F.
