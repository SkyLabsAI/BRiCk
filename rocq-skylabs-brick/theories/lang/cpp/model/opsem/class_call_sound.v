(*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)

(** * Soundness of the rules for class values across calls

A call that initializes an object of class type ([wp_init_call]) gives the
location of the object to the callee. The callee constructs its result
there ([ret_slot], [plan_return_class]). [init_receive] then holds: the
result object is the object at the location.

- The caller first checks that the machine keeps the storage at the
  location ([Acheck_obj], the law [mem_interp_check_obj]). This gives
  [type_ptr], thus [reference_to] for the initialized object. The storage
  stays with the machine: the callee gets it when the construction of the
  result starts ([Aclaim_obj]).
- Then the machine evaluates the items of the call and calls the function as
  for the other calls ([plan_icall]). After the call, the machine checks that
  the result object is at the location ([KFinit_ret]). The check always
  holds, because the callee uses the location of the caller.
- Member calls and operator calls ([wp_init_member_call],
  [wp_init_operator_call]) use the same steps ([plan_imcall]), with the
  object and the dispatch of [virt_sound.v] and [mcall_sound.v]. *)

Require Import skylabs.iris.extra.proofmode.proofmode.
Require Import skylabs.iris.extra.bi.errors.

Require Import skylabs.lang.cpp.logic.
Require Import skylabs.lang.cpp.logic.dispatch.
Require Import skylabs.lang.cpp.model.opsem.sound_base.
Require Import skylabs.lang.cpp.model.opsem.aux_sound.
Require Import skylabs.lang.cpp.model.opsem.array_sound.
Require Import skylabs.lang.cpp.model.opsem.call_sound.
Require Import skylabs.lang.cpp.model.opsem.ctor_sound.
Require Import skylabs.lang.cpp.model.opsem.virt_sound.
(* For the module types of the parameters of the functor. *)
Require Import skylabs.lang.cpp.model.opsem.ref_sound.
Require Import skylabs.lang.cpp.model.opsem.func_sound.
Require Import skylabs.lang.cpp.model.opsem.subobj_sound.

Module Type class_call_sound_F (Import Mem : OPSEM_MEM) (Import Env : OPSEM_ENV Mem)
    (Import Core : SOUND_CORE Mem Env)
    (func_sound : func_sound_F Mem Env)
    (subobj_sound : subobj_sound_F Mem Env Core)
    (Import ctor_sound : ctor_sound_F Mem Env Core func_sound subobj_sound)
    (Import virt_sound : virt_sound_F Mem Env Core).
Import Env.WPE Env.const Env.builtins Env.cptr Env.destroy Env.initializers Env.call Env.func Env.atomics Env.E Env.S Env.E__newdelete Env.E__bitfield.

#[local] Set Printing Coercions.

Section with_cpp.
  Context {thread_info : biIndex} {Σ : gFunctors} {CL : cpp_logic thread_info Σ}.
  Context {σ : genv}.


  (** The statement of the axiom [ax] of BRiCk. *)
  #[local] Notation RULE ax :=
    ltac:(let T := type of (ax thread_info Σ CL σ) in exact T) (only parsing).

  Lemma wp_init_call : RULE (@E_rules.wp_init_call).
  Proof.
    intros tu ρ f es Q addr ty. rewrite wp_init_unseal.
    iIntros "H" (tu' Hsub) "#M". iIntros (ty' Hty K Φ) "HK".
    iDestruct (denoteModule_weaken with "M") as "#Mtu"; first done.
    iDestruct (observe [| tu ⊧ σ |] with "Mtu") as %Hmod.
    iSpecialize ("H" with "[//]").
    have Hp : plan σ (Finit tu' ρ ty' addr (Ecall f es), K) =
              match decompose_type ty' , plan_icall tu' ρ f es addr with
              | (cv, Tnamed cls) , Some fc =>
                  if q_const cv then Aloop else Acheck_obj (Tnamed cls) addr (fc, K)
              | _ , _ => Aloop
              end by done.
    rewrite /plan_icall in Hp.
    destruct (unptr (type_of f)) as [fty0|] eqn:Hu; last by iDestruct "H" as %[].
    cbv zeta in Hp.
    destruct (as_function (normalize_type fty0)) as [ft|] eqn:Haf;
      last by iDestruct "H" as %[].
    destruct (ft_arity ft) eqn:Har.
    2:{ iApply mwp_loop. rewrite Hp. by destruct (decompose_type ty') as [? []]. }
    destruct (bool_decide _ && _) eqn:Hg.
    2:{ iApply mwp_loop. rewrite Hp. by destruct (decompose_type ty') as [? []]. }
    destruct (decompose_type ty') as [cv t] eqn:Hd.
    destruct t; try by iApply mwp_loop; rewrite Hp.
    move: Hp; case Hc: (q_const cv) => Hp; first by iApply mwp_loop.
    move: Hg => /andb_prop [/bool_decide_eq_true Hlen Hsc].
    iApply mwp_check_obj; first exact: Hp.
    iIntros "!> #T".
    rewrite wp_args_definite //.
    rewrite (call_language_version_sub _ _ Hsub).
    iApply (eval_items_sound with "M H"); [done|exact: order_of_call_not_rl|done| |].
    { rewrite /= map_map. f_equal. apply map_ext => -[t e]. done. }
    iIntros (acc) "H".
    destruct (acc_insert acc nil) as [|fp ps] eqn:Hres; simpl;
      (* The machine passes the argument objects: [pass_copies] without a copy. *)
      iDestruct (pass_copies_elim with "H") as "H".
    { iExFalso. iApply (UNREACHABLE_elim with "H"). }
    iApply mwp_tau; first by rewrite /= Hres. iNext.
    rewrite wp_fptr_unseal. iApply (wp_fptr_m_elim with "H").
    iIntros (r) "H".
    destruct (bool_decide (r = addr)) eqn:Hr;
      last by iApply mwp_loop; rewrite /= Hr.
    apply bool_decide_eq_true in Hr. subst r.
    iApply mwp_tau; first by rewrite /= bool_decide_true. iNext.
    rewrite (early_destroy_scalar _ tu') //.
    iApply (interp_sound with "M H"); first done.
    iIntros "Q". wp_tau.
    iApply ("HK" with "[] [Q]"); last by iApply "Q".
    iIntros (ty'' Hty''). rewrite reference_to_erase -(erase_qualifiers_equiv _ _ Hty'').
    rewrite (erase_qualifiers_equiv _ _ Hty) (erase_qualifiers_named _ _ _ Hd).
    by iApply type_ptr_reference_to.
  Qed.
  (** The temporaries of the initializer are destroyed at the end of the
      initialization ([KFinit_clean]). *)
  Lemma wp_init_clean : RULE (@E_rules.wp_init_clean).
  Proof.
    intros tu ρ ty e addr Q. rewrite wp_init_unseal.
    iIntros "H" (tu' Hsub) "#M". iIntros (ty' Hty K Φ) "HK".
    wp_tau. iSpecialize ("H" $! tu' with "[//] M"). iSpecialize ("H" $! ty' with "[//]").
    iApply "H". iIntros (free) "#T H".
    wp_tau. iApply (interp_sound with "M H"); first done.
    iIntros "Q". wp_tau. by iApply ("HK" with "T Q").
  Qed.

  (** ** Member calls and operator calls *)

  (** The end of a call that initializes the object at [p] ([KFinit_ret],
      [init_receive]). *)
  Lemma init_ret_sound tu tu' ts es ps (p r : ptr) free (Q : epred) K Φ :
    sub_module tu tu' -> scalar_params tu' ts = true -> length ts = length es ->
    denoteModule tu' -∗
    interp tu (FreeTemps.seqs_rev (early_destroy tu
      (zip_with (fun '((ty, _) : type * Expr) (p : ptr) => (ty, p)) (combine ts es) ps)))
      (init_receive p r Q) -∗
    (Q -∗ WPm (Fret (Rtemps free), K) Φ) -∗
    WPm (Fret (Robj r), KFinit_ret tu' p (call_ifree ts ps) free :: K) Φ.
  Proof.
    iIntros (Hsub Hsc Hlen) "#M H HK".
    destruct (bool_decide (r = p)) eqn:Hr; last by iApply mwp_loop; rewrite /= Hr.
    apply bool_decide_eq_true in Hr. subst r.
    iApply mwp_tau; first by rewrite /= bool_decide_true. iNext.
    rewrite (early_destroy_scalar _ tu') //.
    iApply (interp_sound with "M H"); first done.
    iIntros "Q". wp_tau. iApply "HK". by iApply "Q".
  Qed.

  Lemma init_mcall_direct_sound tu tu' ρ c eo arrow fn this_ty fty obj es p
      (Q : FreeTemps.t -> epred) K Φ :
    sub_module tu tu' ->
    plan σ c = plan_mcall_fin tu' ρ eo arrow obj (normalize_type fty) es
                 (CallMIFin (Tmember_func this_ty (normalize_type fty)) (_global fn) p) K ->
    denoteModule tu' -∗
    wp_mcall tu ρ arrow (dispatch Direct fty fn this_ty) eo obj fty es
      (fun res free => init_receive p res (Q free)) -∗
    (∀ free, Q free -∗ WPm (Fret (Rtemps free), K) Φ) -∗
    WPm c Φ.
  Proof.
    iIntros (Hsub Hp) "#M H HK".
    iApply (wp_mcall_fin_sound with "M H"); [done|exact: Hp|].
    iIntros (ft acc this ps Hsc Hlen Hres) "H".
    iApply mwp_tau; first by rewrite /= Hres. iNext.
    rewrite /dispatch /wp_mfptr wp_fptr_unseal. iApply (wp_fptr_m_elim with "H").
    iIntros (r) "H". by iApply (init_ret_sound with "M H HK").
  Qed.

  Lemma init_mcall_static_sound tu tu' ρ c eo arrow fn this_ty fty obj es p
      (Q : FreeTemps.t -> epred) K Φ :
    sub_module tu tu' ->
    plan σ c = plan_mcall_fin tu' ρ eo arrow obj (normalize_type fty) es
                 (CallSIFin (normalize_type fty) (_global fn) p) K ->
    denoteModule tu' -∗
    wp_mcall tu ρ arrow (dispatch Static fty fn this_ty) eo obj fty es
      (fun res free => init_receive p res (Q free)) -∗
    (∀ free, Q free -∗ WPm (Fret (Rtemps free), K) Φ) -∗
    WPm c Φ.
  Proof.
    iIntros (Hsub Hp) "#M H HK".
    iApply (wp_mcall_fin_sound with "M H"); [done|exact: Hp|].
    iIntros (ft acc this ps Hsc Hlen Hres) "H".
    iApply mwp_tau; first by rewrite /= Hres. iNext.
    rewrite /dispatch wp_fptr_unseal. iApply (wp_fptr_m_elim with "H").
    iIntros (r) "H". by iApply (init_ret_sound with "M H HK").
  Qed.

  Lemma init_mcall_virtual_sound tu tu' ρ c eo arrow fn this_ty tq cls fty obj es p
      (Q : FreeTemps.t -> epred) K Φ :
    sub_module tu tu' ->
    decompose_type this_ty = (tq, Tnamed cls) ->
    plan σ c = plan_mcall_fin tu' ρ eo arrow obj (normalize_type fty) es
                 (CallVIFin tq cls fn (normalize_type fty) p) K ->
    denoteModule tu' -∗
    wp_mcall tu ρ arrow (dispatch Virtual fty fn this_ty) eo obj fty es
      (fun res free => init_receive p res (Q free)) -∗
    (∀ free, Q free -∗ WPm (Fret (Rtemps free), K) Φ) -∗
    WPm c Φ.
  Proof.
    iIntros (Hsub Hdec Hp) "#M H HK".
    iApply (wp_mcall_fin_sound with "M H"); [done|exact: Hp|].
    iIntros (ft acc this ps Hsc Hlen Hres) "H".
    iApply mwp_tau; first by rewrite /= Hres. iNext.
    rewrite /dispatch Hdec /resolve_virtual.
    iDestruct "H" as (path) "H".
    destruct (get_impl cls path fn) as [[[fa impl] off]|] eqn:Hgi; last first.
    { (* the machine loops on the dispatch through virtual bases *)
      destruct (dispatch.vdispatch σ cls path fn) eqn:Hvd;
        last by iDestruct "H" as "[_ []]".
      iApply (mwp_mem _ _
        (Floop, KFinit_ret tu' p (call_ifree ft.(ft_params) ps) (acc_free acc 1) :: K));
        first done.
      iSplit; last by iNext; iApply mwp_loop.
      iIntros (m) "Hm". iDestruct "H" as "[H _]".
      iDestruct "H" as (q) "(D & %Hne & _)".
      iDestruct (mem_interp_derivation with "Hm D") as %Hd; first done.
      iPureIntro. split.
      + exists path. split; first done. split; first exact/Hd. by rewrite Hgi Hvd.
      + move=> c' [path' [_ [/Hd -> Hc]]]. by rewrite Hgi Hvd in Hc. }
    iApply (mwp_mem _ _
      (Fcall (Tmember_func (tqualified tq (Tnamed impl)) (normalize_type fty)) fa
         (_offset_ptr this off :: ps),
       KFinit_ret tu' p (call_ifree ft.(ft_params) ps) (acc_free acc 1) :: K));
      first done.
    iSplit.
    - iIntros (m) "Hm". iDestruct "H" as "[H _]".
      iDestruct "H" as (q) "(D & %Hne & _)".
      iDestruct (mem_interp_derivation with "Hm D") as %Hd; first done.
      iPureIntro. split.
      + exists path. split; first done. split; first exact/Hd. by rewrite Hgi.
      + move=> c' [path' [_ [/Hd -> Hc]]]. by rewrite Hgi in Hc.
    - iDestruct "H" as "[_ H]". iNext.
      rewrite /wp_mfptr wp_fptr_unseal. iApply (wp_fptr_m_elim with "H").
      iIntros (r) "H". by iApply (init_ret_sound with "M H HK").
  Qed.

  (** The continuation of [wp_init_m] for a call that initializes the object
      at [addr] of a class type: [Acheck_obj] gives [reference_to]. *)
  Lemma init_check_sound tu ρ ty ty' cv cls (addr : ptr) e (Q : FreeTemps.t -> epred) K Φ :
    ty ≡ ty' -> decompose_type ty' = (cv, Tnamed cls) ->
    plan σ (Finit tu ρ ty' addr e, K) = Acheck_obj (Tnamed cls) addr (Ficall tu ρ addr e, K) ->
    (∀ free, (∀ ty'' : type, [| equiv (A:=type) ty ty'' |] -∗ reference_to ty'' addr) -∗ Q free -∗
       WPm (Fret (Rtemps free), K) Φ) -∗
    ▷ ((∀ free, Q free -∗ WPm (Fret (Rtemps free), K) Φ) -∗ WPm (Ficall tu ρ addr e, K) Φ) -∗
    WPm (Finit tu ρ ty' addr e, K) Φ.
  Proof.
    iIntros (Hty Hd Hp) "HK H".
    iApply mwp_check_obj; first exact: Hp.
    iIntros "!> #T". iApply "H". iIntros (free) "Q". iApply ("HK" with "[] Q").
    iIntros (ty'' Hty''). rewrite reference_to_erase -(erase_qualifiers_equiv _ _ Hty'').
    rewrite (erase_qualifiers_equiv _ _ Hty) (erase_qualifiers_named _ _ _ Hd).
    by iApply type_ptr_reference_to.
  Qed.

  (* [Hrs] rewrites [receiver_shape_of]: [simpl] must not unfold it. *)
  #[local] Arguments receiver_shape_of : simpl never.

  Lemma wp_init_member_call : RULE (@E_rules.wp_init_member_call).
  Proof.
    intros tu ρ arrow ct f fty es addr vc cv nm obj ty Q Hagg _ Hrs. rewrite wp_init_unseal.
    iIntros "H" (tu' Hsub) "#M". iIntros (ty' Hty K Φ) "HK".
    destruct (decompose_type ty') as [cv' t] eqn:Hd.
    destruct t; try by iApply mwp_loop; rewrite /= Hd.
    destruct (q_const cv') eqn:Hc; first by iApply mwp_loop; rewrite /= Hd Hc.
    iApply (init_check_sound with "HK"); [done|exact: Hd|by rewrite /= Hd Hc|].
    iIntros "!> HK".
    rewrite -(call_language_version_sub _ _ Hsub).
    destruct ct.
    - destruct (decompose_type (tqualified cv (Tnamed nm))) as [tq t'] eqn:Hdec.
      destruct t'; try by iApply mwp_loop; rewrite /= /plan_imcall Hagg /= Hrs Hdec.
      iApply (init_mcall_virtual_sound with "M H HK"); [done|exact: Hdec|].
      by rewrite /= /plan_imcall Hagg /= Hrs Hdec.
    - iApply (init_mcall_direct_sound with "M H HK"); first done.
      by rewrite /= /plan_imcall Hagg.
    - iApply (init_mcall_static_sound with "M H HK"); first done.
      by rewrite /= /plan_imcall Hagg.
  Qed.

  (** The machine loops on a virtual call whose object expression is a
      conversion to a virtual base ([plan_imcall]). *)
  Lemma wp_init_member_call_vbase : RULE (@E_rules.wp_init_member_call_vbase).
  Proof.
    intros * Hagg _ Hrs. rewrite wp_init_unseal.
    iIntros "_" (tu' Hsub) "_". iIntros (ty' Hty K Φ) "HK".
    destruct (decompose_type ty') as [cv' t] eqn:Hd.
    destruct t; try by iApply mwp_loop; rewrite /= Hd.
    destruct (q_const cv') eqn:Hc; first by iApply mwp_loop; rewrite /= Hd Hc.
    iApply (init_check_sound with "HK"); [done|exact: Hd|by rewrite /= Hd Hc|].
    iIntros "!> _". iApply mwp_loop. by rewrite /= /plan_imcall Hagg /= Hrs.
  Qed.

  Lemma wp_init_operator_call : RULE (@E_rules.wp_init_operator_call).
  Proof.
    intros tu ρ addr oo oi es ty Q. rewrite wp_init_unseal.
    iIntros "H" (tu' Hsub) "#M". iIntros (ty' Hty K Φ) "HK".
    destruct (decompose_type ty') as [cv' t] eqn:Hd.
    destruct t; try by iApply mwp_loop; rewrite /= Hd.
    destruct (q_const cv') eqn:Hc; first by iApply mwp_loop; rewrite /= Hd Hc.
    iApply (init_check_sound with "HK"); [done|exact: Hd|by rewrite /= Hd Hc|].
    iIntros "!> HK".
    iDestruct (denoteModule_weaken with "M") as "#Mtu"; first done.
    iDestruct (observe [| tu ⊧ σ |] with "Mtu") as %Hmod.
    have Hp : plan σ (Ficall tu' ρ addr (Eoperator_call oo oi es), K) =
              plan_imcall σ tu' ρ addr (Eoperator_call oo oi es) K by done.
    rewrite /plan_imcall (call_language_version_sub _ _ Hsub) in Hp.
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
      all: iIntros (r) "H".
      all: by iApply (init_ret_sound with "M H HK").
    - destruct es as [|eobj es]; first by iDestruct "H" as "[]".
      destruct (receiver_shape_of Virtual eobj) eqn:Hrs;
        [|by iApply mwp_loop; rewrite Hp..].
      destruct (decompose_type (type_of eobj)) as [tq t'] eqn:Hdec.
      destruct t'; try by iApply mwp_loop; rewrite Hp /= ?Hdec.
      iApply (init_mcall_virtual_sound with "M H HK"); [done|exact: Hdec|].
      by rewrite Hp /= ?Hdec.
    - destruct es as [|eobj es]; first by iDestruct "H" as "[]".
      by iApply (init_mcall_direct_sound with "M H HK").
    - by iApply mwp_loop; rewrite Hp.
  Qed.
End with_cpp.

End class_call_sound_F.
