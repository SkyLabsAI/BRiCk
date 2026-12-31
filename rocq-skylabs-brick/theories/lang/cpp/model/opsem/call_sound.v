(*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)

(** * Soundness of the rules for function calls: the caller side

Each lemma of this file has the statement of an axiom of [logic/expr.v]
([RULE]). The proof uses the model of the weakest preconditions
([WpModel]). The callee side is in [func_sound.v]. *)

Require Import skylabs.iris.extra.proofmode.proofmode.
Require Import skylabs.iris.extra.bi.errors.

Require Import skylabs.lang.cpp.logic.
Require Import skylabs.lang.cpp.model.opsem.sound_base.
Require Import skylabs.lang.cpp.model.opsem.aux_sound.
Require Import skylabs.lang.cpp.model.opsem.ref_sound.
(* For the module types of the parameters of the functor. *)
Require Import skylabs.lang.cpp.model.opsem.array_sound.

Module Type call_sound_F (Import Mem : OPSEM_MEM) (Import Env : OPSEM_ENV Mem)
    (Import aux_sound : aux_sound_F Mem Env)
    (array_sound : array_sound_F Mem Env aux_sound)
    (Import ref_sound : ref_sound_F Mem Env aux_sound array_sound).
Import Env.WPE Env.const Env.builtins Env.cptr Env.destroy Env.initializers Env.call Env.func Env.atomics Env.E Env.S Env.E__newdelete Env.E__bitfield.

#[local] Set Printing Coercions.

(** ** Facts about types and values *)

Lemma call_val_related_ptr {σ : genv} ty p w :
  val_related ty (Vptr p) w -> w = Vptr p.
Proof. remember (Vptr p) as v eqn:Hv. induction 1; subst; try done; auto. Qed.

(** A scalar type is trivially destructible in each translation unit. *)
Lemma scalar_type_trivially_destructible tu ty r :
  scalar_type ty = Some r -> is_trivially_destructible tu ty = true.
Proof.
  rewrite /scalar_type. destruct ty => //=.
  rewrite !qual_norm_decompose_type.
  destruct (decompose_type (Tqualified q ty)) as [cv rty]; simpl.
  destruct (q_volatile _) => //. by destruct rty.
Qed.

(** A parameter type of the machine ([param_ok]) is trivially destructible
    in each translation unit. *)
Lemma param_ok_trivially_destructible tu ty :
  param_ok ty = true -> is_trivially_destructible tu ty = true.
Proof.
  rewrite /param_ok. destruct (scalar_type ty) as [r|] eqn:Hs.
  - move=> _. exact: scalar_type_trivially_destructible Hs.
  - by destruct ty.
Qed.

(** A parameter of class type of the machine ([class_param] in the running
    unit [tu']) is not trivially destructible in each unit that [tu']
    contains. *)
Lemma class_param_not_trivial tu tu' ty :
  sub_module tu tu' -> class_param tu' ty = true -> is_trivially_destructible tu ty = false.
Proof.
  move=> Hsub. rewrite /class_param. destruct ty => //.
  destruct (types tu' !! gn) as [g'|] eqn:Hg' => //. destruct g' => //. move=> Hnt.
  have -> : is_trivially_destructible tu (Tnamed gn) =
            match types tu !! gn with
            | Some (Gunion u) => u.(u_trivially_destructible)
            | Some (Gstruct s) => s.(s_trivially_destructible)
            | Some (Gopaque o) => o.(o_trivially_destructible)
            | _ => false
            end by reflexivity.
  destruct (types tu !! gn) as [g|] eqn:Hg => //.
  have [g2 [Hg2 Hle]] := sub_module_preserves_globdecl Hsub Hg.
  rewrite Hg' in Hg2. case: Hg2 => ?. subst g2.
  destruct g => //=; simpl in Hle; try done.
  move: Hle. case_bool_decide as Heq => // _. subst.
  by destruct (s_trivially_destructible s).
Qed.

(** The parameter types of the machine in the running unit [tu']. *)
Definition scalar_params (tu' : translation_unit) (ts : list type) : bool :=
  forallb (param_ok_in tu') ts.

(** The immediate destructions of [wp_args] for the parameters of the
    machine ([call_ifree]). *)
Lemma early_destroy_scalar tu tu' ts es ps :
  sub_module tu tu' -> scalar_params tu' ts = true -> length ts = length es ->
  early_destroy tu (zip_with (fun '((ty, _) : type * Expr) (p : ptr) => (ty, p)) (combine ts es) ps) =
  omap (fun '(t, p) => if param_ok t then Some (FreeTemps.delete None t p) else None) (zip ts ps).
Proof.
  move=> Hsub. elim: ts es ps => [|t ts IH] [|e es] [|p ps] //=.
  move=> /andb_prop [Ht Hts] [Hlen].
  rewrite /early_destroy /=.
  destruct (param_ok t) eqn:Hp.
  - rewrite (param_ok_trivially_destructible _ _ Hp) /=. f_equal. exact: IH.
  - move: Ht. rewrite /param_ok_in Hp /= => Hc.
    rewrite (class_param_not_trivial _ _ _ Hsub Hc) /=. exact: IH.
Qed.

Lemma call_language_version_sub tu tu' :
  sub_module tu tu' -> language_version tu' = language_version tu.
Proof. move=> Hsub. by rewrite /language_version (abi_compat _ _ Hsub). Qed.

Lemma order_of_call_not_rl v : evaluation_order.order_of v OOCall <> evaluation_order.rl.
Proof. rewrite /evaluation_order.order_of. by case_match. Qed.

Section with_cpp.
  Context {thread_info : biIndex} {Σ : gFunctors} {CL : cpp_logic thread_info Σ}.
  Context {σ : genv}.


  (** The statement of the axiom [ax] of BRiCk. *)
  #[local] Notation RULE ax :=
    ltac:(let T := type of (ax thread_info Σ CL σ) in exact T) (only parsing).

  (** ** The items of a call *)

  (** The computation of the logic for an item ([wp_call] and [wp_arg]). *)
  Definition item_m (tu : translation_unit) (ρ : region) (it : call_item)
      (Q : ptr -> FreeTemps.t -> epred) : mpred :=
    match it with
    | CIfun e => wp_operand tu ρ e (fun v fr => Exists fp, [| v = Vptr fp |] ** Q fp fr)
    | CIarg ty e =>
        Forall p, wp_initialize tu ρ ty p e (fun free =>
          Q p (if is_trivially_destructible tu ty then free
               else (FreeTemps.delete None ty p >*> free)%free))
    | CIobj arrow e => read_arrow tu ρ arrow e Q
    (* Only the complete machine makes this item. *)
    | CImptr _ _ _ => False
    end.

  (** The check of the object pointer of a member call ([KFthis]). *)
  Lemma this_ref_sound ty p r free K Φ :
    (r = Rloc p free \/ exists w, r = Rval w free /\ w = Vptr p) ->
    reference_to ty p ⊢ ▷ WPm (Fret (Rloc p free), K) Φ -∗
    WPm (Fret r, KFthis ty :: K) Φ.
  Proof.
    iIntros (Hr) "#R H".
    iApply (mwp_mem _ _ (Fret (Rloc p free), K)).
    { by destruct Hr as [-> | [w [-> ->]]]. }
    iSplit; last done. iIntros (m) "Hm".
    iDestruct (mem_interp_ref with "Hm R") as %Hm.
    iPureIntro. split; first done. by move=> c' [_ ->].
  Qed.

  Lemma item_sound tu tu' ρ it Q K Φ :
    sub_module tu tu' ->
    denoteModule tu' -∗ item_m tu ρ it Q -∗
    (∀ p free, Q p free -∗ WPm (Fret (Rloc p free), K) Φ) -∗
    WPm (Farg tu' ρ it, K) Φ.
  Proof.
    iIntros (Hsub) "#M H HK". destruct it as [e|ty e|arrow e|arrow e pf]; simpl; last by iDestruct "H" as "[]".
    - wp_tau. rewrite wp_operand_unseal.
      iApply ("H" $! tu' with "[//] M"). iIntros (v free) "_ Q". iIntros (w Hw).
      iDestruct "Q" as (fp) "[-> Q]". rewrite (call_val_related_ptr _ _ _ Hw).
      wp_tau. by iApply "HK".
    - destruct (scalar_type ty) as [[ty' c]|] eqn:Hs; last first.
      { destruct (ref_type ty) as [r|] eqn:Hr; first by iApply (arg_ref_sound with "M H HK"); rewrite ?Hr.
        (* A parameter of class type ([class_param]). *)
        destruct ty; try by iApply mwp_loop; rewrite /= ?Hs ?Hr.
        destruct (class_param tu' (Tnamed gn)) eqn:Hc;
          last by iApply mwp_loop; rewrite /= ?Hs ?Hr Hc.
        iApply mwp_alloc_obj; first by rewrite /= ?Hs ?Hr Hc.
        iIntros "!>" (p). iSpecialize ("H" $! p).
        iApply (initialize_class_sound with "M H"); [done|done|].
        iIntros (free) "_ Q". wp_tau.
        rewrite (class_param_not_trivial _ _ _ Hsub Hc). by iApply "HK". }
      iApply mwp_alloc; first by rewrite /= Hs.
      iIntros "!>" (p) "Hp".
      iApply (initialize_sound with "M H [Hp]"); first done.
      { iIntros (ty'' c' Hs'). rewrite Hs in Hs'. by case: Hs' => <- _. }
      iIntros (free) "Q". wp_tau.
      rewrite (scalar_type_trivially_destructible _ _ _ Hs). by iApply "HK".
    - rewrite /read_arrow. destruct arrow.
      + destruct (unptr (drop_qualifiers (type_of e))) as [t|] eqn:Ht;
          last by iDestruct "H" as "[]".
        iApply mwp_tau; first by rewrite /= Ht. iNext.
        rewrite wp_operand_unseal. iApply ("H" $! tu' with "[//] M").
        iIntros (v free) "_ H". iIntros (w Hw).
        destruct v; try by iDestruct "H" as "[]".
        rewrite (call_val_related_ptr _ _ _ Hw). iDestruct "H" as "[R H]".
        iApply (this_ref_sound with "R"); first by right; eauto.
        iIntros "!>". by iApply "HK".
      + rewrite /wp_glval. destruct (valcat_of e) eqn:Hvc.
        2: by iApply mwp_loop; rewrite /= /glval_cat Hvc.
        all: iApply mwp_tau; first by rewrite /= /glval_cat Hvc.
        all: iNext; rewrite ?wp_lval_unseal ?wp_xval_unseal.
        all: iApply ("H" $! tu' with "[//] M"); iIntros (p free) "R H".
        all: iApply (this_ref_sound with "[R]"); [by left|by rewrite -reference_to_erase|].
        all: iIntros "!>"; by iApply "HK".
  Qed.

  (** The evaluation of the items in the order [nd] ([nd_seqs']). The
      finished items are in [acc]. *)
  Lemma args_nd_sound tu tu' ρ fin (Q : list ptr -> FreeTemps.t -> epred) K Φ :
    sub_module tu tu' ->
    forall n pending acc, n = length pending ->
    denoteModule tu' -∗
    wp.nd_seqs' n (map (item_m tu ρ) pending)
      (fun ts F => Q (acc_insert acc ts) (acc_free acc F)) -∗
    (∀ acc', Q (acc_insert acc' nil) (acc_free acc' 1) -∗
       WPm (Fargs evaluation_order.nd tu' ρ nil acc' fin, K) Φ) -∗
    WPm (Fargs evaluation_order.nd tu' ρ pending acc fin, K) Φ.
  Proof.
    move=> Hsub. elim=> [|n IH] [|it0 post0] acc //= Hn; iIntros "#M H HK".
    - by iApply ("HK" with "H").
    - iApply mwp_pure; first done.
      { eexists. exists nil, it0, post0. split; first done. reflexivity. }
      iIntros "!>" (c' (pre & it & post & Hsplit & ->)).
      iSpecialize ("H" $! (map (item_m tu ρ) pre) (map (item_m tu ρ) post)
                     (item_m tu ρ it) with "[%]").
      { by rewrite -(map_cons (item_m tu ρ)) Hsplit map_app. }
      rewrite /wp.Mbind /wp.Mmap length_map -map_app.
      iApply (item_sound with "M H"); first done.
      iIntros (p f) "H". wp_tau.
      iApply (IH (pre ++ post) ((length pre, p, f) :: acc) with "M H HK").
      move: Hn (f_equal length Hsplit). rewrite !length_app /=. lia.
  Qed.

  (** [wp_args] for a function of definite arity. *)
  Lemma wp_args_definite tu ρ eo pre ts es Q :
    length ts = length es ->
    wp_args tu ρ eo pre (ts, Ar_Definite) es Q ⊣⊢
    wp.eval eo (pre ++ map (fun '(t, e) => item_m tu ρ (CIarg t e)) (combine ts es))
      (fun ps fs =>
         let '(pre', ps') := split_at (length pre) ps in
         pass_copies tu (map fst (combine ts es)) ps' (fun ps' =>
           Q pre' ps'
             (FreeTemps.seqs_rev (early_destroy tu
                (zip_with (fun '((ty, _) : type * Expr) (p : ptr) => (ty, p)) (combine ts es) ps'))) fs)).
  Proof.
    move=> Hlen. rewrite /wp_args /check_arity Hlen Nat.compare_refl /setup_args.
    rewrite split_at_firstn_skipn Hlen firstn_all skipn_all /= app_nil_r.
    done.
  Qed.

  (** The evaluation of the items in the order [eo] ([eval]). *)
  Lemma eval_items_sound tu tu' ρ eo ls items fin Q K Φ :
    sub_module tu tu' -> eo <> evaluation_order.rl -> items <> nil ->
    ls = map (item_m tu ρ) items ->
    denoteModule tu' -∗ wp.eval eo ls Q -∗
    (∀ acc, Q (acc_insert acc nil) (acc_free acc 1) -∗
       WPm (Fargs evaluation_order.nd tu' ρ nil acc fin, K) Φ) -∗
    WPm (Fargs eo tu' ρ items nil fin, K) Φ.
  Proof.
    iIntros (Hsub Hrl Hne ->) "#M H HK". destruct eo => //=.
    - iApply (args_nd_sound _ _ _ _ _ _ _ Hsub (length (map (item_m tu ρ) items))
                with "M H HK").
      by rewrite length_map.
    - destruct items as [|it post] => //=.
      wp_tau. rewrite /wp.Mbind /wp.Mmap.
      iApply (item_sound with "M H"); first done.
      iIntros (p f) "H". wp_tau.
      iApply (args_nd_sound _ _ _ _ _ _ _ Hsub (length (map (item_m tu ρ) post))
                post [(0, p, f)] with "M H HK").
      by rewrite length_map.
  Qed.

  (** The evaluation of the items in the order [rl] ([seqs] of the reversed
      list): the machine evaluates the last pending item first. *)
  Lemma args_rl_sound tu tu' ρ fin K Φ :
    sub_module tu tu' ->
    forall pending acc (Q' : list ptr -> FreeTemps.t -> epred),
    denoteModule tu' -∗
    wp.seqs (map (item_m tu ρ) (rev pending)) Q' -∗
    (∀ ts F, [| length ts = length pending |] -∗ Q' ts F -∗ ∀ acc',
       [| acc_insert acc' nil = acc_insert acc (rev ts) |] -∗
       [| acc_free acc' 1 = acc_free acc F |] -∗
       WPm (Fargs evaluation_order.rl tu' ρ nil acc' fin, K) Φ) -∗
    WPm (Fargs evaluation_order.rl tu' ρ pending acc fin, K) Φ.
  Proof.
    move=> Hsub pending. remember (length pending) as n eqn:Hn.
    elim: n pending Hn => [|n IH] pending Hn acc Q'; iIntros "#M H HK".
    - destruct pending => //=. iSpecialize ("HK" $! nil _ with "[//] H").
      by iApply ("HK" $! acc with "[//] [//]").
    - destruct pending as [|it post] => //.
      set pre := removelast (it :: post). set itl := List.last post it.
      have Hsplit : it :: post = pre ++ [itl].
      { rewrite /pre /itl.
        have -> : List.last post it = List.last (it :: post) it by destruct post.
        by apply app_removelast_last. }
      have Hlen : length pre = length post.
      { move: (f_equal length Hsplit). rewrite length_app /=. lia. }
      iApply mwp_tau; first done. iNext.
      rewrite Hsplit rev_app_distr /= /wp.Mseq /wp.Mbind /wp.Mmap.
      iApply (item_sound with "M H"); first done.
      iIntros (p f) "H". wp_tau. rewrite removelast_app // /= app_nil_r -Hlen.
      iApply (IH pre with "M H"); first by move: Hn => /= [->].
      iIntros (ts F Hts) "Q". iIntros (acc' Hins Hfree).
      iApply ("HK" with "[%] Q [%] [%]").
      + by rewrite /= Hts.
      + have Hl : length pre = length (rev ts).
        { rewrite length_rev Hts Hlen. by move: Hn => /= [->]. }
        by rewrite Hins /= Hl firstn_all skipn_all.
      + by rewrite Hfree.
  Qed.

  Lemma eval_items_rl_sound tu tu' ρ ls items fin Q K Φ :
    sub_module tu tu' -> ls = map (item_m tu ρ) items ->
    denoteModule tu' -∗ wp.eval evaluation_order.rl ls Q -∗
    (∀ acc, Q (acc_insert acc nil) (acc_free acc 1) -∗
       WPm (Fargs evaluation_order.rl tu' ρ nil acc fin, K) Φ) -∗
    WPm (Fargs evaluation_order.rl tu' ρ items nil fin, K) Φ.
  Proof.
    iIntros (Hsub ->) "#M H HK". rewrite /= /wp.Mmap -map_rev.
    iApply (args_rl_sound with "M H"); first done.
    iIntros (ts F _) "Q". iIntros (acc' Hins Hfree).
    iApply "HK". by rewrite Hins Hfree.
  Qed.

  (** The call: the items, the call step, then the immediate destructions.
      The stack then receives the result object. *)
  Lemma wp_call_sound tu tu' ρ vc f es (Q : ptr -> FreeTemps.t -> epred) K Φ :
    sub_module tu tu' ->
    denoteModule tu' -∗
    wp_call tu ρ (evaluation_order.order_of (language_version tu) OOCall) (type_of f) f es Q -∗
    (∀ r free, Q r free -∗
       WPm (Fret (Robj r), KFrecv vc (type_of (Ecall f es)) free :: K) Φ) -∗
    WPm (Feval vc tu' ρ (Ecall f es), K) Φ.
  Proof.
    iIntros (Hsub) "#M H HK".
    iDestruct (denoteModule_weaken with "M") as "#Mtu"; first done.
    iDestruct (observe [| tu ⊧ σ |] with "Mtu") as %Hmod.
    iSpecialize ("H" with "[//]").
    have Hp : plan σ (Feval vc tu' ρ (Ecall f es), K) =
              plan_ecall vc tu' ρ f es (type_of (Ecall f es)) K by destruct vc.
    rewrite /plan_ecall in Hp.
    destruct (unptr (type_of f)) as [fty0|] eqn:Hu; last by iDestruct "H" as %[].
    cbv zeta in Hp.
    destruct (as_function (normalize_type fty0)) as [ft|] eqn:Haf;
      last by iDestruct "H" as %[].
    destruct (ft_arity ft) eqn:Har; last by iApply mwp_loop.
    destruct (bool_decide _ && _) eqn:Hg; last by iApply mwp_loop.
    move: Hg => /andb_prop [/bool_decide_eq_true Hlen Hsc].
    iApply mwp_tau; first exact: Hp. iNext.
    rewrite wp_args_definite //.
    rewrite (call_language_version_sub _ _ Hsub).
    iApply (eval_items_sound with "M H"); [done|exact: order_of_call_not_rl|done| |].
    { rewrite /= map_map. f_equal. apply map_ext => -[t e]. done. }
    iIntros (acc) "H".
    destruct (acc_insert acc nil) as [|fp ps] eqn:Hres; simpl;
      (* The machine passes the argument objects: the case of [pass_copies]
         without a copy. *)
      iDestruct (pass_copies_elim with "H") as "H".
    { iExFalso. iApply (UNREACHABLE_elim with "H"). }
    iApply mwp_tau; first by rewrite /= Hres. iNext.
    rewrite wp_fptr_unseal. iApply (wp_fptr_m_elim with "H").
    iIntros (r) "H". wp_tau.
    rewrite (early_destroy_scalar _ tu') //.
    iApply (interp_sound with "M H"); first done.
    iIntros "Q". wp_tau. by iApply "HK".
  Qed.

  (** ** The receive step *)

  Lemma glval_receive_sound vc (r p : ptr) rty (free : FreeTemps.t) K Φ :
    vc = VCl \/ vc = VCx ->
    r |-> primR (Tref (erase_qualifiers rty)) (cQp.mut 1) (Vref p) -∗
    (reference_to rty p -∗ WPm (Fret (Rloc p free), K) Φ) -∗
    WPm (Fret (Robj r), KFrecv vc rty free :: K) Φ.
  Proof.
    iIntros (Hvc) "R HK".
    rewrite _at_primR _at_tptsto_fuzzyR.
    iDestruct "R" as "(_ & #T & %v' & %Hv & R)".
    iDestruct (has_type_ref' with "T") as "#Ref".
    iApply (mwp_load _ _ _ _ (Vptr p)).
    { by destruct Hvc as [-> | ->]. }
    iSplit.
    - iExists _, v'. by iFrame.
    - iIntros "!>" (w Hw). rewrite (call_val_related_ptr _ _ _ Hw).
      iApply (mwp_free with "R"); first done.
      iIntros "!>". iApply "HK".
      by rewrite -(reference_to_ty_eq _ _ _ (ty_eq_erase_l rty)).
  Qed.

  (** The receive step of an operand, for a result with [has_type]. *)
  Lemma operand_receive_sound (r : ptr) rty (free : FreeTemps.t) (Q : val -> epred) K Φ :
    operand_receive rty r (fun v => has_type v rty ** Q v) -∗
    (∀ v, has_type v rty -∗ Q v -∗
       ∀ w, [| val_related rty v w |] -∗ WPm (Fret (Rval w free), K) Φ) -∗
    WPm (Fret (Robj r), KFrecv VCo rty free :: K) Φ.
  Proof.
    iIntros "R HK". rewrite operand_receive.unlock /=.
    iDestruct "R" as (v) "[R [#T Q]]".
    rewrite _at_tptsto_fuzzyR. iDestruct "R" as (v' Hv) "R".
    iApply (mwp_load _ _ _ _ v); first done.
    iSplit.
    - iExists _, v'. by iFrame.
    - iIntros "!>" (w Hw). iApply (mwp_free with "R"); first done.
      iIntros "!>". iApply ("HK" with "T Q").
      iPureIntro. by apply val_related_erase.
  Qed.

  (** ** The rules *)

  Lemma wp_lval_call : RULE (@E_rules.wp_lval_call).
  Proof.
    intros tu ρ f es Q ty. rewrite wp_lval_unseal.
    iIntros "H" (tu' Hsub) "#M". iIntros (K Φ) "HK".
    iApply (wp_call_sound with "M H"); first done.
    iIntros (r free) "H". iDestruct "H" as (p) "[R Q]".
    iApply (glval_receive_sound with "R"); first by left.
    iIntros "Ref". iApply ("HK" with "Ref Q").
  Qed.

  Lemma wp_xval_call : RULE (@E_rules.wp_xval_call).
  Proof.
    intros tu ρ f es Q ty. rewrite wp_xval_unseal.
    iIntros "H" (tu' Hsub) "#M". iIntros (K Φ) "HK".
    iApply (wp_call_sound with "M H"); first done.
    iIntros (r free) "H". iDestruct "H" as (p) "[R Q]".
    iApply (glval_receive_sound with "R"); first by right.
    iIntros "Ref". iApply ("HK" with "Ref Q").
  Qed.

  (** The rule [wp_operand_call], with a receive step that also gives
      [has_type v ty]. *)
  Lemma wp_operand_call_typed_sound tu ρ f es Q (ty := type_of (Ecall f es)) :
    wp_call tu ρ (evaluation_order.order_of (language_version tu) OOCall) (type_of f) f es
      (fun res free => operand_receive ty res (fun v => has_type v ty ** Q v free))
    ⊢ wp_operand tu ρ (Ecall f es) Q.
  Proof.
    rewrite wp_operand_unseal.
    iIntros "H" (tu' Hsub) "#M". iIntros (K Φ) "HK".
    iApply (wp_call_sound with "M H"); first done.
    iIntros (r free) "H".
    iApply (operand_receive_sound with "H"). iIntros (v) "T Q". iApply ("HK" with "T Q").
  Qed.

  (**
  TODO(discrepancy): [operand_receive] gives [tptsto_fuzzyR ty q v] for the
  result object. This gives only [has_type_or_undef v ty]. The model of
  [wp_operand] ([wp_operand_well_typed]) gives [has_type v (type_of e)] to the
  postcondition, and [has_type Vundef ty] is false for a non-<<void>> scalar
  type. Thus, a specification of the callee whose result object holds
  [Vundef] makes the rule unprovable. The smallest fix to BRiCk: use
  [initializedR] in place of [tptsto_fuzzyR] in [operand_receive]
  ([initializedR ty q v] is [has_type v ty] with [tptsto_fuzzyR ty q v]).
  [wp_operand_call_typed_sound] proves the rule with this fix.
  *)
  Lemma wp_operand_call : RULE (@E_rules.wp_operand_call).
  Proof.
  Admitted.
End with_cpp.

End call_sound_F.

(** The files that most of the other files use, as one module type. Thus a
    functor takes one parameter for them. *)
Module Type SOUND_CORE (Mem : OPSEM_MEM) (Env : OPSEM_ENV Mem) :=
  aux_sound_F Mem Env <+ array_sound_F Mem Env <+ ref_sound_F Mem Env
  <+ call_sound_F Mem Env.
