(*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)

(** * Soundness of member calls with a virtual or a static dispatch

The caller side of [dispatch Virtual] and [dispatch Static] ([logic/expr.v]).
The machine evaluates the object and the arguments as for a direct dispatch
([plan_mcall_fin], the same order and guard as [plan_mcall]).

- Virtual dispatch ([Fvcall], [plan_vcall]): after the arguments, the machine
  reads the derivation of the object from the memory ([mem_derivation]),
  finds the final overrider with [get_impl], adjusts [this] to the class of
  the overrider, and calls the code. This follows [resolve_virtual]. The law
  [mem_interp_derivation] connects [mem_derivation] to [derivationR].
- Static dispatch ([CallSFin]): the machine evaluates the object, then calls
  [_global fn] without the object.

The lemmas of this file are used by the rules in [mcall_sound.v]. *)

Require Import skylabs.iris.extra.proofmode.proofmode.
Require Import skylabs.iris.extra.bi.errors.

Require Import skylabs.lang.cpp.logic.
Require Import skylabs.lang.cpp.logic.dispatch.
Require Import skylabs.lang.cpp.model.opsem.sound_base.
Require Import skylabs.lang.cpp.model.opsem.aux_sound.
Require Import skylabs.lang.cpp.model.opsem.call_sound.
(* For the module types of the parameters of the functor. *)
Require Import skylabs.lang.cpp.model.opsem.array_sound.
Require Import skylabs.lang.cpp.model.opsem.ref_sound.

Module Type virt_sound_F (Import Mem : OPSEM_MEM) (Import Env : OPSEM_ENV Mem)
    (Import Core : SOUND_CORE Mem Env).
Import Env.WPE Env.const Env.builtins Env.cptr Env.destroy Env.initializers Env.call Env.func Env.atomics Env.E Env.S Env.E__newdelete Env.E__bitfield.

#[local] Set Printing Coercions.

Section with_cpp.
  Context {thread_info : biIndex} {Σ : gFunctors} {CL : cpp_logic thread_info Σ}.
  Context {σ : genv}.


  (** The immediate destructions of the arguments of a call. *)
  #[local] Notation arg_destroy tu ts es ps :=
    (FreeTemps.seqs_rev (early_destroy tu
       (zip_with (fun '((ty, _) : type * Expr) (p : ptr) => (ty, p)) (combine ts es) ps))).

  (** The evaluation of the object and of the arguments of a member call
      ([plan_mcall_fin]). The continuation gets the object pointer [this]
      and the argument pointers [ps]. *)
  Lemma wp_mcall_fin_sound tu tu' ρ c eo arrow obj fty es fin invoke
      (Q : ptr -> FreeTemps.t -> epred) K Φ :
    sub_module tu tu' ->
    plan σ c = plan_mcall_fin tu' ρ eo arrow obj (normalize_type fty) es fin K ->
    denoteModule tu' -∗
    wp_mcall tu ρ arrow invoke eo obj fty es Q -∗
    (∀ ft acc this ps,
       [| scalar_params tu' ft.(ft_params) = true |] -∗
       [| length ft.(ft_params) = length es |] -∗
       [| acc_insert acc nil = this :: ps |] -∗
       invoke this ps (fun v => interp tu (arg_destroy tu ft.(ft_params) es ps)
                                  (Q v (acc_free acc 1))) -∗
       WPm (Fargs (if eo is evaluation_order.rl then evaluation_order.rl
                   else evaluation_order.nd) tu' ρ nil acc (fin ft.(ft_params)), K) Φ) -∗
    WPm c Φ.
  Proof.
    iIntros (Hsub Hp) "#M H HK".
    iDestruct (denoteModule_weaken with "M") as "#Mtu"; first done.
    iDestruct (observe [| tu ⊧ σ |] with "Mtu") as %Hmod.
    rewrite /wp_mcall. iSpecialize ("H" with "[//]").
    rewrite /plan_mcall_fin in Hp.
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
    all: by iApply ("HK" $! ft acc this ps with "[%] [//] [//] H").
  Qed.

  (** The end of a call: the immediate destructions, then the stack
      receives the result object. *)
  Lemma call_ret_sound tu tu' vc rty ts es ps r free (Q : ptr -> FreeTemps.t -> epred) K Φ :
    sub_module tu tu' ->
    scalar_params tu' ts = true -> length ts = length es ->
    denoteModule tu' -∗
    interp tu (arg_destroy tu ts es ps) (Q r free) -∗
    (∀ r free, Q r free -∗ WPm (Fret (Robj r), KFrecv vc rty free :: K) Φ) -∗
    WPm (Fret (Robj r), KFcall_ret tu' vc rty (call_ifree ts ps) free :: K) Φ.
  Proof.
    iIntros (Hsub Hsc Hlen) "#M H HK". wp_tau.
    rewrite (early_destroy_scalar _ tu') //.
    iApply (interp_sound with "M H"); first done.
    iIntros "Q"; wp_tau; by iApply "HK".
  Qed.

  (** ** Virtual dispatch *)

  (** The member call with a virtual dispatch on an object of the static
      type [this_ty], of class [cls]. *)
  Lemma wp_mcall_virtual_sound tu tu' ρ c vc eo arrow fn this_ty tq cls fty obj es rty
      (Q : ptr -> FreeTemps.t -> epred) K Φ :
    sub_module tu tu' ->
    decompose_type this_ty = (tq, Tnamed cls) ->
    plan σ c = plan_mcall_fin tu' ρ eo arrow obj (normalize_type fty) es
                 (CallVFin vc tq cls fn (normalize_type fty) rty) K ->
    denoteModule tu' -∗
    wp_mcall tu ρ arrow (dispatch Virtual fty fn this_ty) eo obj fty es Q -∗
    (∀ r free, Q r free -∗ WPm (Fret (Robj r), KFrecv vc rty free :: K) Φ) -∗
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
        (Floop, KFcall_ret tu' vc rty (call_ifree ft.(ft_params) ps) (acc_free acc 1) :: K));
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
       KFcall_ret tu' vc rty (call_ifree ft.(ft_params) ps) (acc_free acc 1) :: K));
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
      iIntros (r) "H". by iApply (call_ret_sound with "M H HK").
  Qed.

  (** The plan of a member call with a virtual or a static dispatch. *)
  Lemma plan_emcall_vs_eq tu tu' ρ vc arrow ct fn fty obj es vk cv nm K :
    ct <> Direct ->
    sub_module tu tu' ->
    arrow_aggregate_type arrow (decltype_of_expr obj) = Some (vk, cv, nm) ->
    plan σ (Feval vc tu' ρ (Emember_call arrow (inl (fn, ct, fty)) obj es), K) =
    match ct with
    | Virtual =>
        match receiver_shape_of Virtual obj, decompose_type (tqualified cv (Tnamed nm)) with
        | RPlain, (tq, Tnamed cls) =>
            plan_mcall_fin tu' ρ (evaluation_order.order_of (language_version tu) OOCall)
              arrow obj (normalize_type fty) es
              (CallVFin vc tq cls fn (normalize_type fty)
                 (type_of (Emember_call arrow (inl (fn, ct, fty)) obj es))) K
        | _, _ => Aloop
        end
    | _ =>
        plan_mcall_fin tu' ρ (evaluation_order.order_of (language_version tu) OOCall)
          arrow obj (normalize_type fty) es
          (CallSFin vc (normalize_type fty) (_global fn)
             (type_of (Emember_call arrow (inl (fn, ct, fty)) obj es))) K
    end.
  Proof.
    move=> Hct Hsub Hagg. rewrite -(call_language_version_sub _ _ Hsub).
    destruct ct => //; by destruct vc; rewrite /= /plan_emcall_vs Hagg.
  Qed.

  (** The rules for [Emember_call] with a virtual dispatch. *)
  Lemma wp_emcall_virtual_sound tu tu' ρ vc arrow fn fty obj es vk cv nm
      (Q : ptr -> FreeTemps.t -> epred) K Φ :
    sub_module tu tu' ->
    arrow_aggregate_type arrow (decltype_of_expr obj) = Some (vk, cv, nm) ->
    receiver_shape_of Virtual obj = RPlain ->
    denoteModule tu' -∗
    wp_mcall tu ρ arrow (dispatch Virtual fty fn (tqualified cv (Tnamed nm)))
      (evaluation_order.order_of (language_version tu) OOCall) obj fty es Q -∗
    (∀ r free, Q r free -∗
       WPm (Fret (Robj r),
            KFrecv vc (type_of (Emember_call arrow (inl (fn, Virtual, fty)) obj es)) free :: K) Φ) -∗
    WPm (Feval vc tu' ρ (Emember_call arrow (inl (fn, Virtual, fty)) obj es), K) Φ.
  Proof.
    iIntros (Hsub Hagg Hrs) "#M H HK".
    have Hp := plan_emcall_vs_eq _ _ ρ vc _ Virtual fn fty _ es _ _ _ K ltac:(done) Hsub Hagg.
    rewrite Hrs in Hp.
    destruct (decompose_type (tqualified cv (Tnamed nm))) as [tq t] eqn:Hdec.
    destruct t; try by iApply mwp_loop; rewrite Hp.
    by iApply (wp_mcall_virtual_sound with "M H HK").
  Qed.

  (** The machine loops on a virtual call whose object expression is a
      conversion to a virtual base. *)
  Lemma wp_emcall_vbase_loop tu tu' ρ vc arrow fn fty obj es vk cv nm e0 vty nv K Φ :
    sub_module tu tu' ->
    arrow_aggregate_type arrow (decltype_of_expr obj) = Some (vk, cv, nm) ->
    receiver_shape_of Virtual obj = RVbase e0 vty nv ->
    ⊢ WPm (Feval vc tu' ρ (Emember_call arrow (inl (fn, Virtual, fty)) obj es), K) Φ.
  Proof.
    move=> Hsub Hagg Hrs. iApply mwp_loop.
    by rewrite (plan_emcall_vs_eq _ _ ρ vc _ Virtual fn fty _ es _ _ _ K ltac:(done) Hsub Hagg) Hrs.
  Qed.

  (** The operator call with a method of virtual dispatch
      ([operator_impl.MFunc fn Virtual fty]). *)
  Lemma wp_opcall_virtual_sound tu tu' ρ c vc eo fn fty eobj es rty
      (Q : ptr -> FreeTemps.t -> epred) K Φ :
    sub_module tu tu' ->
    receiver_shape_of Virtual eobj = RPlain ->
    plan σ c = match receiver_shape_of Virtual eobj, decompose_type (type_of eobj) with
               | RPlain, (tq, Tnamed cls) =>
                   plan_mcall_fin tu' ρ eo false eobj (normalize_type fty) es
                     (CallVFin vc tq cls fn (normalize_type fty) rty) K
               | _, _ => Aloop
               end ->
    denoteModule tu' -∗
    wp_mcall tu ρ false (dispatch Virtual fty fn (type_of eobj)) eo eobj fty es Q -∗
    (∀ r free, Q r free -∗ WPm (Fret (Robj r), KFrecv vc rty free :: K) Φ) -∗
    WPm c Φ.
  Proof.
    iIntros (Hsub Hrs Hp) "#M H HK". rewrite Hrs in Hp.
    destruct (decompose_type (type_of eobj)) as [tq t] eqn:Hdec.
    destruct t; try by iApply mwp_loop; rewrite Hp.
    by iApply (wp_mcall_virtual_sound with "M H HK").
  Qed.

  (** ** Static dispatch *)

  (** A static member function called through an object: the object, the
      arguments, then the call of [_global fn] without the object. *)
  Lemma wp_mcall_static_sound tu tu' ρ c vc eo arrow fn this_ty fty obj es rty
      (Q : ptr -> FreeTemps.t -> epred) K Φ :
    sub_module tu tu' ->
    plan σ c = plan_mcall_fin tu' ρ eo arrow obj (normalize_type fty) es
                 (CallSFin vc (normalize_type fty) (_global fn) rty) K ->
    denoteModule tu' -∗
    wp_mcall tu ρ arrow (dispatch Static fty fn this_ty) eo obj fty es Q -∗
    (∀ r free, Q r free -∗ WPm (Fret (Robj r), KFrecv vc rty free :: K) Φ) -∗
    WPm c Φ.
  Proof.
    iIntros (Hsub Hp) "#M H HK".
    iApply (wp_mcall_fin_sound with "M H"); [done|exact: Hp|].
    iIntros (ft acc this ps Hsc Hlen Hres) "H".
    iApply mwp_tau; first by rewrite /= Hres. iNext.
    rewrite /dispatch wp_fptr_unseal. iApply (wp_fptr_m_elim with "H").
    iIntros (r) "H". by iApply (call_ret_sound with "M H HK").
  Qed.

  Lemma wp_emcall_static_sound tu tu' ρ vc arrow fn fty obj es vk cv nm
      (Q : ptr -> FreeTemps.t -> epred) K Φ :
    sub_module tu tu' ->
    arrow_aggregate_type arrow (decltype_of_expr obj) = Some (vk, cv, nm) ->
    denoteModule tu' -∗
    wp_mcall tu ρ arrow (dispatch Static fty fn (tqualified cv (Tnamed nm)))
      (evaluation_order.order_of (language_version tu) OOCall) obj fty es Q -∗
    (∀ r free, Q r free -∗
       WPm (Fret (Robj r),
            KFrecv vc (type_of (Emember_call arrow (inl (fn, Static, fty)) obj es)) free :: K) Φ) -∗
    WPm (Feval vc tu' ρ (Emember_call arrow (inl (fn, Static, fty)) obj es), K) Φ.
  Proof.
    iIntros (Hsub Hagg) "#M H HK".
    have Hp := plan_emcall_vs_eq _ _ ρ vc _ Static fn fty _ es _ _ _ K ltac:(done) Hsub Hagg.
    by iApply (wp_mcall_static_sound with "M H HK").
  Qed.
End with_cpp.

End virt_sound_F.
