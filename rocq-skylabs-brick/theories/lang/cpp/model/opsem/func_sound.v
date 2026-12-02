(*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)

(** * Soundness of the rules for the code of functions

The lemma [_at_func_atR_ok] proves the axiom [_at_func_atR_ok] of [compile.v]: the
weakest precondition of a function ([wp_func]) gives the weakest
precondition of its code ([wp_fptr]). The check [<: COMPILE_SIG] of
[OpsemModel] ([sound_all.v]) compares its statement with the axiom. The
other axioms of [compile.v] are in [mcall_sound.v] and [ctor_sound.v]. *)

Require Import skylabs.iris.extra.proofmode.proofmode.
Require Import skylabs.iris.extra.bi.errors.

Require Import skylabs.lang.cpp.logic.
Require Import skylabs.lang.cpp.compile.
Require Import skylabs.lang.cpp.model.opsem.sound_base.

Module Type func_sound_F (Import Mem : OPSEM_MEM) (Import Env : OPSEM_ENV Mem).
Import Env.WPE Env.const Env.builtins Env.cptr Env.destroy Env.initializers Env.call Env.func Env.atomics Env.E Env.S Env.E__newdelete Env.E__bitfield.

#[local] Set Printing Coercions.

Section with_cpp.
  Context {thread_info : biIndex} {Σ : gFunctors} {CL : cpp_logic thread_info Σ}.
  Context {σ : genv}.

  (** The weakest precondition [wp_const] is its model. *)
  Lemma wp_const_unfold tu from to p ty Q :
    wp_const tu from to p ty Q = wp_const_m tu from to p ty Q.
  Proof. by rewrite -wp_const_unseal. Qed.


  (** [o] is code with a body. *)
  Definition has_body (o : ObjValue) : Prop :=
    match o with
    | Ofunction f => f.(f_body) <> None
    | Omethod m => m.(m_body) <> None
    | Oconstructor c => c.(c_body) <> None
    | Odestructor d => d.(d_body) <> None
    | Ovar _ _ => False
    end.

  (** Let [o] be code with a body, and let [o'] be greater than or equal to
      [o]. Then the machine cannot tell [o] from [o']: the two have the same
      type and the same entry configuration. *)
  Lemma code_ler o o' args K :
    has_body o -> ObjValue_ler o o' ->
    type_of_value o' = type_of_value o /\
    enter_code σ o' args K = enter_code σ o args K.
  Proof using Type.
    rewrite /ObjValue_ler /type_of_value.
    destruct o as [|f|m|c|d], o' as [|f'|m'|c'|d'] => //= Hb.
    - destruct (f_body f) eqn:?, (f_body f') eqn:? => //;
        repeat (case_bool_decide => //); move=> _;
        destruct f, f'; by simplify_eq/=.
    - (* [enter_code] runs only the user-defined bodies; [OrDefault_le]
         relates a user-defined body only to the same body. *)
      destruct m as [r cl q ps cc ar ex atr [b|]], m' as [r' cl' q' ps' cc' ar' ex' atr' [b'|]];
        simpl in * => // Hle.
      all: try destruct b; try destruct b'; simpl in Hle.
      all: repeat match type of Hle with
             | context [@bool_decide ?P ?d] =>
                 destruct (@bool_decide_reflect P d); simpl in Hle; try discriminate
             end.
      all: destruct_and?; subst; done.
    - (* [enter_code] runs only user-defined constructor bodies;
         [OrDefault_le] relates such a body only to the same body. *)
      destruct c as [cls ps cc ar ex [b|]], c' as [cls' ps' cc' ar' ex' [b'|]];
        simpl in * => // Hle.
      all: try destruct b; try destruct b'; simpl in Hle.
      all: repeat match type of Hle with
             | context [@bool_decide ?P ?d] =>
                 destruct (@bool_decide_reflect P d); simpl in Hle; try discriminate
             end.
      all: destruct_and?; subst; try done.
    - (* [DtorBody_le] relates a destructor body only to the same body. *)
      destruct d as [cls cc ex [b|]], d' as [cls' cc' ex' [b'|]];
        simpl in * => // Hle.
      all: try destruct b; try destruct b'; simpl in Hle.
      all: repeat match type of Hle with
             | context [@bool_decide ?P ?d] =>
                 destruct (@bool_decide_reflect P d); simpl in Hle; try discriminate
             end.
      all: destruct_and?; subst; try done.
  Qed.

  (** The call step. The code at [fp] is greater than or equal to [o].
      After the step, the machine has the symbols of the program. *)
  Lemma mwp_call ft fp args o K Φ :
    ft = type_of_value o -> has_body o ->
    (∀ m, ⎡mem_interp m⎤ -∗ [| exists o', mem_code σ fp o' /\ ObjValue_ler o o' |]) ∧
    ▷ (denoteModule (genv_tu σ) -∗ WPm (enter_code σ o args K) Φ)
    ⊢ WPm (Fcall ft fp args, K) Φ.
  Proof.
    iIntros (Hft Hb) "H". iApply mwp_lift_nomem; first done.
    iSplit.
    { iIntros (m) "Hm". iDestruct "H" as "[H _]".
      iDestruct ("H" with "Hm") as %(o' & Hcode & Hle). iPureIntro.
      have [Hty _] := code_ler o o' args K Hb Hle.
      rewrite -Hty in Hft.
      rewrite /mstep /=. split; [by eauto 6|]. by move=> ?? []. }
    iIntros "!>" (m c'). rewrite /mstep /=.
    iIntros ([[o1 [Ho1 [_ ->]]] _]) "Hm".
    iAssert ⌜exists o', mem_code σ fp o' /\ ObjValue_ler o o'⌝%I as %(o' & Hcode & Hle).
    { iDestruct "H" as "[H _]". by iDestruct ("H" with "Hm") as %?. }
    have ? : o1 = o' by eapply mem_code_det. subst o1.
    have [_ ->] := code_ler o o' args K Hb Hle.
    iDestruct (mem_interp_module with "Hm") as "#M".
    iDestruct "H" as "[_ H]". iFrame "Hm". by iApply "H".
  Qed.

  (** The binding of the parameters. The machine makes each <<const>>
      parameter constant, in the order of [bind_vars]. *)
  Lemma bind_sound tu ts args (ρ : option ptr -> region) racc body ret
      (Q : region -> list (ptr * decltype) -> epred) K Φ :
    bind_vars tu Ar_Definite ts args ρ Q -∗
    (∀ ρ' consts, Q ρ' consts -∗
       WPm (Fbind nil nil ρ' (rev consts ++ racc) body ret, K) Φ) -∗
    WPm (Fbind ts args (ρ None) racc body ret, K) Φ.
  Proof.
    elim: ts args ρ racc Q => [|[x ty] ts IH] [|p args] ρ racc Q /=.
    - iIntros "Q HK". by iApply ("HK" $! _ nil with "Q").
    - iIntros "Q". by iDestruct (ERROR_elim with "Q") as "[]".
    - iIntros "Q". by iDestruct (ERROR_elim with "Q") as "[]".
    - destruct (q_const (decompose_type ty).1) eqn:Hq.
      + iIntros "W HK". rewrite wp_const_unfold.
        iApply mwp_tau; first by rewrite /= Hq. iNext.
        iApply "W". iIntros "W". wp_tau.
        iApply (IH with "W"). iIntros (ρ' consts) "Q".
        iSpecialize ("HK" $! ρ' ((p, _) :: consts) with "Q").
        by rewrite /= -app_assoc.
      + iIntros "W HK". iApply mwp_tau; first by rewrite /= Hq. iNext.
        iApply (IH with "W HK").
  Qed.

  (** The machine makes a parameter mutable ([wp_make_mutable]). *)
  Lemma mutable_conv_sound tu p ty suffix (Q : epred) K Φ :
    wp_make_mutable tu p ty Q -∗
    (Q -∗ WPm (Fmutables suffix, K) Φ) -∗
    WPm (Fmutables ((p, ty) :: suffix), K) Φ.
  Proof.
    iIntros "W HK". rewrite wp_const_unfold. wp_tau. iApply "W". iIntros "Q". wp_tau.
    by iApply "HK".
  Qed.

  (** The logic keeps a parameter that is not a scalar [const]: the machine
      does not change it, or it loops ([plan_const]). *)
  Lemma mutable_skip_sound p ty suffix (Q : epred) K Φ :
    scalar_param ty = false ->
    Q -∗
    (Q -∗ WPm (Fmutables suffix, K) Φ) -∗
    WPm (Fmutables ((p, ty) :: suffix), K) Φ.
  Proof.
    iIntros (Hs) "Q HK". wp_tau.
    destruct (decompose_type ty) as [cv rty] eqn:Hd.
    destruct (q_const cv) eqn:Hc.
    - iApply mwp_tau; first by rewrite /= /plan_const Hd Hc.
      iNext. wp_tau. by iApply "HK".
    - iApply mwp_loop. rewrite /= /plan_const Hd Hc bool_decide_true //.
      move: Hs. rewrite /scalar_param Hd /=. by destruct rty.
  Qed.

  (** [wp_make_mutables] makes the parameters mutable in the reverse order
      of the list. *)
  Lemma mutables_sound tu consts suffix (Q : epred) K Φ :
    wp_make_mutables tu consts Q -∗
    (Q -∗ WPm (Fmutables suffix, K) Φ) -∗
    WPm (Fmutables (rev consts ++ suffix), K) Φ.
  Proof.
    elim: consts suffix Q => [|[p ty] consts IH] suffix Q /=.
    - iIntros "Q HK". by iApply "HK".
    - iIntros "W HK". rewrite -app_assoc /=. iApply (IH with "W"). iIntros "W".
      rewrite /wp_make_mutable_opt.
      destruct (scalar_param ty) eqn:Hs; first by iApply (mutable_conv_sound with "W HK").
      destruct (is_trivially_destructible tu ty); last by iApply (mutable_skip_sound with "W HK").
      iDestruct "W" as "[W|W]".
      + by iApply (mutable_conv_sound with "W HK").
      + by iApply (mutable_skip_sound with "W HK").
  Qed.


  Lemma _at_func_atR_ok tu :
    tu ⊧ σ -> forall (f : Func) (p : ptr),
    p |-> func_atR f
    ⊢ ∀ ls Q, wp_func tu f ls Q -∗ wp_fptr (type_of_value (Ofunction f)) p ls Q.
  Proof.
    intros Hmod f p. iIntros "#C" (ls Q) "W". rewrite wp_fptr_unseal /wp_fptr_m.
    iModIntro. iSplit.
    { iPureIntro. rewrite /type_of_value /=. by eexists (f_cc f), (f_arity f), _, _. }
    iIntros (K Φ) "HK". rewrite wp_func.unlock.
    destruct (f_body f) as [[body|b]|] eqn:Hbody;
      last by iDestruct (ERROR_elim with "W") as "[]".
    2: { iApply (mwp_call _ _ _ (Ofunction f)); [done|by rewrite /= Hbody|].
         iSplit; first by iIntros (m) "Hm"; iApply (mem_interp_code_at with "Hm C"); rewrite Hbody.
         iIntros "!> _". iApply mwp_loop. by rewrite /enter_code Hbody. }
    iApply (mwp_call _ _ _ (Ofunction f)); [done|by rewrite /= Hbody|].
    iSplit; first by iIntros (m) "Hm"; iApply (mem_interp_code_at with "Hm C"); rewrite Hbody.
    rewrite /enter_code Hbody.
    destruct (f_arity f) eqn:Har; last by iIntros "!> _"; iApply mwp_loop.
    iIntros "!> #M".
    iApply (bind_sound with "W"). iIntros (ρ consts) "W". rewrite app_nil_r.
    wp_tau. rewrite wp_unseal.
    iApply ("W" $! (genv_tu σ) with "[%] M"); first exact: genv_compat_submodule.
    iIntros (rt _) "Q". rewrite /Kcleanup /Kat_exit /=. wp_tau.
    rewrite -(app_nil_r (rev consts)). iApply (mutables_sound with "Q").
    iIntros "Q". wp_tau. rewrite /Kreturn /=.
    iAssert (∀ pr, (|={⊤}=> ▷ Q pr) -∗
      WPm (Fret Rdone, KFcallee (f_return f) (ReturnVal pr) :: K) Φ)%I with "[HK]" as "Hret".
    { iIntros (pr) ">Q". wp_tau. by iApply "HK". }
    destruct rt; simpl; try done; try by iApply "Hret".
    all: destruct (drop_qualifiers (f_return f)) eqn:Hret;
      try by iDestruct (ERROR_elim with "Q") as "[]".
    all: destruct (q_const (take_qualifiers (f_return f))) eqn:Hc;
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
  (* [_at_ctor_atR_ok] and [_at_dtor_atR_ok] are in [ctor_sound.v]. *)

End with_cpp.

End func_sound_F.
