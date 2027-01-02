(*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)

(** * Soundness of the rules for statements

Each lemma of this file has the statement of an axiom of [logic/stmt.v]
([RULE]). The proof uses the model of the weakest preconditions
([WpModel]). *)

Require Import skylabs.iris.extra.proofmode.proofmode.
Require Import skylabs.iris.extra.bi.errors.

Require Import skylabs.lang.cpp.syntax.goto_facts.
Require Import skylabs.lang.cpp.logic.
Require Import skylabs.lang.cpp.model.opsem.sound_base.
Require Import skylabs.lang.cpp.model.opsem.aux_sound.
Require Import skylabs.lang.cpp.model.opsem.array_sound.
Require Import skylabs.lang.cpp.model.opsem.ref_sound.
Require Import skylabs.lang.cpp.model.opsem.call_sound.

Module Type stmt_sound_F (Import Mem : OPSEM_MEM) (Import Env : OPSEM_ENV Mem)
    (Import Core : SOUND_CORE Mem Env).
Import Env.WPE Env.const Env.builtins Env.cptr Env.destroy Env.initializers Env.call Env.func Env.atomics Env.E Env.S Env.E__newdelete Env.E__bitfield.

#[local] Set Printing Coercions.
#[local] Open Scope free_scope.

(** ** The exits of a statement with a header *)

Lemma goto_exits_pre_stmt l init decl ss s0 :
  pre_stmt init decl = Some ss ->
  is_label l (goto_exits (Sseq (ss ++ [s0]))) = true ->
  is_label l (if init is Some i then goto_exits i else nil) = true \/
  is_label l (goto_exits s0) = true /\ is_label l (goto_targets s0) = false.
Proof.
  destruct init as [i|], decl as [d|]; try done; move=> [<-]; cbn [app].
  - apply goto_exits_after_init_decl.
  - apply goto_exits_after_init.
  - intros H%goto_exits_after_decl. by right.
Qed.

Lemma goto_in_app_l ls ls' rt : goto_in ls rt -> goto_in (labels_app ls ls') rt.
Proof. destruct rt => //. by rewrite /goto_in is_label_app => ->. Qed.

Lemma goto_in_app_r ls ls' rt : goto_in ls' rt -> goto_in (labels_app ls ls') rt.
Proof. destruct rt => //. rewrite /goto_in is_label_app => ->. apply orb_true_r. Qed.

Lemma goto_in_if init decl e thn els ss rt :
  pre_stmt init decl = Some ss ->
  goto_in (goto_exits (Sseq (ss ++ [Sif None None e thn els]))) rt ->
  goto_in (goto_exits (Sif init decl e thn els)) rt.
Proof.
  move=> Hpre. destruct rt as [| | | | | |l] => //.
  move=> /(goto_exits_pre_stmt _ _ _ _ _ Hpre). rewrite /goto_in.
  cbn [goto_exits goto_targets header_can_enter app]. rewrite (is_label_app l (if init is Some _ then _ else _)).
  move=> [-> //|[He Ht]]. apply orb_true_intro; right.
  destruct (header_can_enter init decl); first done. by rewrite is_label_without He Ht.
Qed.

Lemma goto_in_switch init decl e b ss rt :
  pre_stmt init decl = Some ss ->
  goto_in (goto_exits (Sseq (ss ++ [Sswitch None None e b]))) rt ->
  goto_in (goto_exits (Sswitch init decl e b)) rt.
Proof.
  move=> Hpre. destruct rt as [| | | | | |l] => //.
  move=> /(goto_exits_pre_stmt _ _ _ _ _ Hpre). rewrite /goto_in.
  cbn [goto_exits goto_targets header_can_enter app].
  rewrite (is_label_app l (if init is Some _ then _ else _)).
  move=> [-> //|[He Ht]]. apply orb_true_intro; right.
  destruct (header_can_enter init decl); first done. by rewrite is_label_without He Ht.
Qed.

Lemma goto_in_while decl test body rt :
  goto_in (goto_exits (Sif None decl test body Sbreak)) rt ->
  goto_in (goto_exits (Swhile decl test body)) rt.
Proof. destruct rt, decl => //=; by rewrite !labels_app_nil_r. Qed.

Lemma goto_in_for_body test body rt :
  goto_in (goto_exits (for_body test body)) rt -> goto_in (goto_exits body) rt.
Proof. destruct rt, test => //=; by rewrite labels_app_nil_r. Qed.

Lemma goto_in_for decl test incr body rt :
  goto_in (goto_exits body) rt -> goto_in (goto_exits (Sfor None decl test incr body)) rt.
Proof. by destruct rt, decl. Qed.

Lemma goto_in_for_init init decl test incr body rt :
  goto_in (goto_exits (Sseq [init; Sfor None decl test incr body])) rt ->
  goto_in (goto_exits (Sfor (Some init) decl test incr body)) rt.
Proof.
  destruct rt as [| | | | | |l] => // /goto_exits_after_init. rewrite /goto_in.
  cbn [goto_exits goto_targets header_can_enter app]. rewrite (is_label_app l (goto_exits init)).
  move=> [-> //|[He Ht]]. apply orb_true_intro; right.
  destruct decl; first done. destruct (is_decl init); last done.
  by rewrite is_label_without He Ht.
Qed.

Section with_cpp.
  Context {thread_info : biIndex} {Σ : gFunctors} {CL : cpp_logic thread_info Σ}.
  Context {σ : genv}.

  (** The statement of the axiom [ax] of BRiCk. *)
  #[local] Notation RULE ax :=
    ltac:(let T := type of (ax thread_info Σ CL σ) in exact T) (only parsing).

  (** ** <<break>>, <<continue>> and <<return>> without a value *)

  Lemma wp_break : RULE (@S_rules.wp_break).
  Proof.
    intros tu ρ Q. rewrite wp_unseal.
    iIntros "H" (tu' Hsub) "#M". iIntros (K Φ) "HK".
    wp_tau. by iApply ("HK" with "[//] H").
  Qed.

  Lemma wp_continue : RULE (@S_rules.wp_continue).
  Proof.
    intros tu ρ Q. rewrite wp_unseal.
    iIntros "H" (tu' Hsub) "#M". iIntros (K Φ) "HK".
    wp_tau. by iApply ("HK" with "[//] H").
  Qed.

  Lemma wp_return_void : RULE (@S_rules.wp_return_void).
  Proof.
    intros tu ρ Q Hret. rewrite wp_unseal.
    iIntros "H" (tu' Hsub) "#M". iIntros (K Φ) "HK".
    iApply mwp_tau; first by rewrite /= Hret. iNext.
    by iApply ("HK" with "[//] H").
  Qed.

  (** ** The frame rules for some outcomes *)

  Lemma wp_break_frame : RULE (@S_rules.wp_break_frame).
  Proof.
    intros tu ρ Q Q'. rewrite wp_unseal. iIntros "HQ".
    iApply wp_m_frame_may_exit; first reflexivity.
    iIntros (rt Hrt). simpl in Hrt. subst rt. iApply "HQ".
  Qed.

  Lemma wp_continue_frame : RULE (@S_rules.wp_continue_frame).
  Proof.
    intros tu ρ Q Q'. rewrite wp_unseal. iIntros "HQ".
    iApply wp_m_frame_may_exit; first reflexivity.
    iIntros (rt Hrt). simpl in Hrt. subst rt. iApply "HQ".
  Qed.

  Lemma wp_return_frame : RULE (@S_rules.wp_return_frame).
  Proof.
    intros tu ρ rv Q Q'. rewrite wp_unseal. iIntros "HQ".
    iApply wp_m_frame_may_exit; first reflexivity.
    iIntros (rt Hrt). destruct rv; simpl in Hrt.
    - destruct Hrt as [p ->]. iApply "HQ".
    - subst rt. iApply "HQ".
  Qed.

  Lemma wp_return_nrvo_frame : RULE (@S_rules.wp_return_nrvo_frame).
  Proof.
    intros tu ρ x e Q Q'. rewrite wp_unseal. iIntros "HQ".
    iApply wp_m_frame_may_exit; first reflexivity.
    iIntros (rt [[p ->]|[p ->]]).
    - iDestruct "HQ" as "[HQ _]". iApply "HQ".
    - iDestruct "HQ" as "[_ HQ]". iApply "HQ".
  Qed.

  (** ** Attributes and expressions *)

  Lemma wp_attr : RULE (@S_rules.wp_attr).
  Proof.
    intros tu ρ attrs s Q. rewrite wp_unseal.
    iIntros "H" (tu' Hsub) "#M". iIntros (K Φ) "HK".
    wp_tau. iApply ("H" $! tu' with "[//] M").
    iIntros (rt Hrt) "Q". iApply ("HK" with "[%] Q"). exact: may_exit_goto Hrt.
  Qed.

  (** The machine runs the try-block of [Stry], and not its handlers: it has
      no exceptions. *)
  Lemma wp_try : RULE (@S_rules.wp_try).
  Proof.
    intros tu ρ fn_try body handlers Q. rewrite wp_unseal.
    iIntros "H" (tu' Hsub) "#M". iIntros (K Φ) "HK".
    wp_tau. iApply ("H" $! tu' with "[//] M").
    iIntros (rt Hrt%may_exit_goto) "Q". iApply ("HK" with "[%] Q").
    destruct rt => //. by rewrite /goto_in /= is_label_app Hrt.
  Qed.

  Lemma wp_expr : RULE (@S_rules.wp_expr).
  Proof.
    intros tu ρ e Q. rewrite wp_unseal.
    iIntros "H" (tu' Hsub) "#M". iIntros (K Φ) "HK".
    wp_tau. iApply (discard_sound with "M H"); first done.
    iIntros (free) "H". wp_tau.
    iApply (interp_sound with "M H"); first done.
    iIntros "Q". wp_tau. by iApply ("HK" $! Normal with "[//] Q").
  Qed.

  (** ** <<if>> *)

  Lemma wp_if : RULE (@S_rules.wp_if).
  Proof.
    intros tu ρ init decl e thn els Q. rewrite wp_unseal.
    iIntros "H" (tu' Hsub) "#M". iIntros (K Φ) "HK".
    destruct (pre_stmt init decl) as [ss|] eqn:Hpre.
    - iApply mwp_tau; first by rewrite /= Hpre. iNext.
      iApply ("H" $! tu' with "[//] M").
      iIntros (rt Hrt) "Q". iApply ("HK" with "[%] Q"). exact: goto_in_if Hpre Hrt.
    - iApply mwp_tau; first by rewrite /= Hpre. iNext.
      rewrite wp_operand_unseal.
      iApply ("H" $! tu' with "[//] M"). iIntros (v free) "_ H". iIntros (w Hw).
      destruct (is_true v) as [c|] eqn:Hc; last by iDestruct (ERROR_elim with "H") as "[]".
      iApply truth_sound; [reflexivity|exact Hw|exact Hc|]. iNext.
      iApply (interp_sound with "M H"); first done.
      iIntros "H". wp_tau.
      destruct init, decl; try done.
      destruct c; iApply ("H" $! tu' with "[//] M");
        iIntros (rt Hrt%may_exit_goto) "Q"; iApply ("HK" with "[%] Q");
        destruct rt => //; rewrite /goto_in /= is_label_app Hrt //.
      by rewrite orb_true_r.
  Qed.

  (** ** Blocks *)

  (** A local variable of class type ([plan_decl_class]). The machine
      allocates the storage and keeps it ([Aalloc_obj]); the initializer
      ([wp_init]) gets it. A class object without an initializer loops
      ([default_initialize] is [False] for it). *)
  Lemma decl_class_sound tu tu' ρ x qty init k K Φ :
    sub_module tu tu' ->
    scalar_type qty = None -> array_scalar qty = None ->
    (if (decompose_type qty).2 is Tnamed _ then True else False) ->
    denoteModule tu' -∗ wp_decl tu ρ (Dvar x qty init) k -∗
    (∀ ρ' free, k ρ' free -∗ WPm (Fret (Renv ρ' free), K) Φ) -∗
    WPm (Fdecl tu' ρ (Dvar x qty init), K) Φ.
  Proof.
    iIntros (Hsub Hs Ha Hn) "#M H HK".
    destruct (decompose_type qty) as [cv t] eqn:Hd; simpl in Hn.
    have [cls ?] : exists cls, t = Tnamed cls by destruct t; try done; eauto.
    subst t.
    have Hp : plan σ (Fdecl tu' ρ (Dvar x qty init), K) = plan_decl_class tu' ρ x qty cls init K.
    { by rewrite /= Hs Ha Hd. }
    destruct init as [e|]; last by iApply mwp_loop; rewrite Hp.
    iApply mwp_alloc_obj; first by rewrite Hp. iIntros "!>" (p).
    rewrite /=. iSpecialize ("H" $! p).
    rewrite /wp_initialize qual_norm_decompose_type Hd /=.
    iDestruct (wp_initialize_unqualified_elim_aggregate _ _ _ _ qty with "H") as "H"; [|done|].
    { have := decompose_type_equiv qty. rewrite Hd /=. by symmetry. }
    rewrite wp_init_unseal.
    iApply ("H" $! tu' with "[//] M [//]").
    iIntros (free) "_ H". wp_tau.
    iApply (interp_sound with "M H"); first done.
    iIntros "H". wp_tau. by iApply "HK".
  Qed.

  Lemma decl_sound tu tu' ρ d k K Φ :
    sub_module tu tu' ->
    denoteModule tu' -∗ wp_decl tu ρ d k -∗
    (∀ ρ' free, k ρ' free -∗ WPm (Fret (Renv ρ' free), K) Φ) -∗
    WPm (Fdecl tu' ρ d, K) Φ.
  Proof.
    iIntros (Hsub) "#M H HK".
    destruct d as [x qty init| | | |]; try by iApply mwp_loop.
    rewrite /=.
    destruct (scalar_type qty) as [[ty c]|] eqn:Hst; last first.
    { (* A local array of scalars. *)
      destruct (array_scalar qty) as [[[ety0 c] sz]|] eqn:Ha; last first.
      { destruct (decompose_type qty) as [cv t] eqn:Hd.
        destruct t; try by iApply (decl_ref_sound with "M H HK"); rewrite ?Hd.
        by iApply (decl_class_sound with "M H HK"); rewrite ?Hd. }
      by iApply (decl_array_sound with "M H HK"). }
    destruct init as [e|].
    - iApply mwp_alloc; first by rewrite /= Hst. iIntros "!>" (p) "Hp".
      iSpecialize ("H" $! p).
      iApply (initialize_sound with "M H [Hp]"); first done.
      { iIntros (ty' c' Hst'). rewrite Hst in Hst'. simplify_eq. iExact "Hp". }
      iIntros (free) "H". wp_tau.
      iApply (interp_sound with "M H"); first done.
      iIntros "H". wp_tau. by iApply "HK".
    - destruct c; first by iApply mwp_loop; rewrite /= Hst.
      iApply mwp_alloc; first by rewrite /= Hst. iIntros "!>" (p) "Hp".
      iSpecialize ("H" $! p).
      iMod (default_initialize_sound with "H Hp") as "H"; first done.
      iMod (interp_elim_id with "H") as "H".
      by iApply "HK".
  Qed.

  (** The machine gives the destructions of the declarations in the order
      of [wp_decls], but with a different association. *)
  Lemma decls_sound tu tu' ρ ds acc k K Φ :
    sub_module tu tu' ->
    denoteModule tu' -∗ wp_decls tu ρ ds k -∗
    (∀ ρ' (free free' : FreeTemps), [| equiv free' (free >*> acc) |] -∗ k ρ' free -∗
       WPm (Fret (Renv ρ' free'), K) Φ) -∗
    WPm (Fdecls tu' ρ ds acc, K) Φ.
  Proof.
    move=> Hsub. rewrite wp_decls_eq.
    elim: ds ρ acc k K => [|d ds IH] ρ acc k K /=; iIntros "#M H HK".
    - wp_tau. iMod "H". iApply ("HK" with "[%] H"). by rewrite left_id.
    - iMod "H". wp_tau.
      iApply (decl_sound with "M H"); first done.
      iIntros (ρ1 f1) "H". wp_tau.
      iApply (IH with "M H"). iIntros (ρ' f' free' Hfree) "H".
      iApply ("HK" with "[%] H"). by rewrite Hfree assoc.
  Qed.

  (** ** The stack accepts an outcome

      [accepts P Q K Φ]: the stack [K] accepts the outcomes [P] of a statement
      with the continuation [Q]. *)
  Definition accepts (P : ReturnType -> Prop) (Q : Kpred) (K : list frame)
      (Φ : res -> iProp Σ) : mpred :=
    ∀ rt, [| P rt |] -∗ Q rt -∗ WPm (Fret (Rstmt rt), K) Φ.

  Lemma accepts_mono (P P' : ReturnType -> Prop) Q K Φ :
    (forall rt, P' rt -> P rt) -> accepts P Q K Φ ⊢ accepts P' Q K Φ.
  Proof. iIntros (HP) "H". iIntros (rt Hrt%HP). by iApply "H". Qed.

  Lemma wp_use tu tu' ρ s Q K Φ :
    sub_module tu tu' ->
    denoteModule tu' -∗ wp tu ρ s Q -∗ accepts (may_exit s) Q K Φ -∗
    WPm (Fexec tu' ρ s, K) Φ.
  Proof.
    iIntros (Hsub) "#M H HK". rewrite wp_unseal. by iApply ("H" $! tu' with "[//] M").
  Qed.

  (** [wp_use] for the outcomes that [goto_exits] permits. *)
  Lemma wp_use_exits tu tu' ρ s Q K Φ :
    sub_module tu tu' ->
    denoteModule tu' -∗ wp tu ρ s Q -∗ accepts (goto_in (goto_exits s)) Q K Φ -∗
    WPm (Fexec tu' ρ s, K) Φ.
  Proof.
    iIntros (Hsub) "#M H HK". iApply (wp_use with "M H"); first done.
    iApply (accepts_mono with "HK"). exact: may_exit_goto.
  Qed.

  (** The end of the scope of a declaration ([Kfree] and [KFscope]). *)
  Lemma scope_accepts tu tu' (free free' : FreeTemps) (P : ReturnType -> Prop) (Q : Kpred) K Φ :
    sub_module tu tu' -> free ≡ free' ->
    denoteModule tu' -∗ accepts P Q K Φ -∗
    accepts P (Kfree tu free Q) (KFscope tu' free' :: K) Φ.
  Proof.
    iIntros (Hsub Hfree) "#M HK". iIntros (rt Hrt) "H".
    destruct rt as [| | |p|x p| |l]; try by iApply mwp_loop.
    all: wp_tau; rewrite /= (interp_free _ _ _ _ Hfree).
    all: iApply (interp_sound with "M H"); first done.
    all: iIntros "Q"; wp_tau; by iApply ("HK" with "[%] Q").
  Qed.

  (** ** The frames of the loops *)

  (** The outcome of one iteration of a loop ([Kloop] and [KFloop]). *)
  Lemma loop_accepts tu tu' ρ s (Q : Kpred) K Φ :
    sub_module tu tu' -> (forall rt, may_exit s rt -> goto_in (goto_exits s) rt) ->
    denoteModule tu' -∗ accepts (goto_in (goto_exits s)) Q K Φ -∗
    accepts (goto_in (goto_exits s)) (Kloop (|> wp tu ρ s Q) Q) (KFloop tu' ρ s :: K) Φ.
  Proof.
    iIntros (Hsub Hs) "#M HK". iIntros (rt Hrt) "H".
    destruct rt as [| | |p|x p| |l]; simpl; wp_tau.
    1,3: iApply (wp_use_exits with "M H HK"); done.
    1: by iApply ("HK" $! Normal with "[//] H").
    all: iApply ("HK" with "[%] H"); exact Hrt.
  Qed.

  (** The test of a <<do>> loop ([Kdo_test] and [KFdo]). *)
  Lemma do_test_accepts tu tu' ρ body test (Q : Kpred) K Φ :
    sub_module tu tu' ->
    denoteModule tu' -∗ accepts (goto_in (goto_exits body)) Q K Φ -∗
    accepts (goto_in (goto_exits body))
      (Kdo_test tu ρ test (Kloop (|> wp tu ρ (Sdo body test) Q) Q))
      (KFdo tu' ρ test :: KFloop tu' ρ (Sdo body test) :: K) Φ.
  Proof.
    iIntros (Hsub) "#M HK". iIntros (rt Hrt) "H".
    destruct rt as [| | |p|x p| |l]; simpl; wp_tau.
    1,3: rewrite /wp_test wp_operand_unseal.
    1,2: iApply ("H" $! tu' with "[//] M"); iIntros (v free) "_ H"; iIntros (w Hw).
    1,2: destruct (is_true v) as [c|] eqn:Hc; last by iDestruct (ERROR_elim with "H") as "[]".
    1,2: iApply truth_sound; [reflexivity|exact Hw|exact Hc|]; iNext.
    1,2: iApply (interp_sound with "M H"); first done.
    1,2: iIntros "H"; destruct c; wp_tau; wp_tau; wp_tau.
    1,3: iApply (wp_use_exits with "M H HK"); done.
    1,2: by iApply ("HK" $! Normal with "[//] H").
    1: wp_tau; by iApply ("HK" $! Normal with "[//] H").
    all: wp_tau; iApply ("HK" with "[%] H"); exact Hrt.
  Qed.

  (** The increment of a <<for>> loop ([Kfor_incr] and [KFfor]). *)
  Lemma for_incr_accepts tu tu' ρ incr ls (Q : Kpred) K Φ :
    sub_module tu tu' ->
    denoteModule tu' -∗ accepts (goto_in ls) Q K Φ -∗
    accepts (goto_in ls) (Kfor_incr tu ρ incr Q) (KFfor tu' ρ incr :: K) Φ.
  Proof.
    iIntros (Hsub) "#M HK". iIntros (rt Hrt) "H".
    destruct rt as [| | |p|x p| |l]; simpl.
    1,3: destruct incr as [e|]; wp_tau; last by iApply ("HK" $! Normal with "[//] H").
    1,2: iApply (discard_sound with "M H"); first done.
    1,2: iIntros (free) "H"; wp_tau; iApply (interp_sound with "M H"); first done.
    1,2: iIntros "Q"; wp_tau; by iApply ("HK" $! Normal with "[//] Q").
    all: wp_tau; iApply ("HK" with "[%] H"); exact Hrt.
  Qed.

  (** The end of the body of a <<switch>> ([Kswitch] and [KFswitch_body]). *)
  Lemma switch_accepts ls (Q : Kpred) K Φ :
    accepts (fun rt => goto_in ls rt /\ rt <> Break) Q K Φ
    ⊢ accepts (goto_in ls) (Kswitch Q) (KFswitch_body :: K) Φ.
  Proof.
    iIntros "HK" (rt Hrt) "H".
    destruct rt as [| | |p|x p| |l]; simpl; wp_tau.
    2: by iApply ("HK" $! Normal with "[%] H").
    all: by iApply ("HK" with "[%] H").
  Qed.

  (** ** <<goto>> *)

  (** [Kpast], for each outcome. *)
  Lemma Kpast_goto tu ρ (B : Kpred -> mpred) s ss (Q : Kpred) l :
    Kpast tu ρ B s ss Q (Goto l) =
    if is_label l (back_goto_targets s ss) then wp tu ρ (Sseq (Sgoto l :: s :: ss)) Q
    else if is_label l (head_labels s) then B Q else Q (Goto l).
  Proof.
    rewrite /Kpast /Kinner /Klabels.
    destruct (back_goto_targets s ss), (head_labels s); rewrite /= //; by case_match.
  Qed.

  Lemma Kpast_other tu ρ (B : Kpred -> mpred) s ss (Q : Kpred) rt :
    (if rt is Goto _ then False else True) -> Kpast tu ρ B s ss Q rt = Q rt.
  Proof.
    rewrite /Kpast /Kinner /Klabels.
    by destruct (back_goto_targets s ss), (head_labels s), rt.
  Qed.

  (** [goto l; ss] runs [ss], if its first statement has the label [l]. *)
  Lemma goto_head_sound tu ρ l s ss K Φ :
    is_label l (head_labels s) = true ->
    WPm (Fexec tu ρ (Sseq (s :: ss)), K) Φ ⊢ WPm (Fexec tu ρ (Sseq (Sgoto l :: s :: ss)), K) Φ.
  Proof.
    iIntros (Hl) "H". wp_tau. wp_tau.
    iApply mwp_tau; first by rewrite /= Hl. iNext.
    iApply mwp_tau; first by rewrite /= Hl. iNext. iExact "H".
  Qed.

  (** The outcomes of the statement [s] and of the statements [ss] after it, at
      the frame of the labels of [s]: a <<goto>> of [s] to a label in [ss] does
      not get there. *)
  Definition past (s : Stmt) (ss : list Stmt) (rt : ReturnType) : Prop :=
    if rt is Goto l then
      is_label l (goto_exits s) = true /\ is_label l (block_goto_targets ss) = false \/
      is_label l (goto_exits (Sseq ss)) = true
    else True.

  Lemma past_exits s ss rt :
    past s ss rt -> (if rt is Goto l then is_label l (goto_targets s) = false else True) ->
    goto_in (goto_exits (Sseq (s :: ss))) rt.
  Proof.
    destruct rt as [| | | | | |l] => //. rewrite /goto_in goto_exits_block_cons.
    by move=> [[-> ->]|->] -> //=; rewrite orb_true_r.
  Qed.

  Lemma past_back s ss l :
    past s ss (Goto l) -> is_label l (inner_goto_targets s) = true ->
    is_label l (back_goto_targets s ss) = true.
  Proof.
    rewrite is_label_back_goto_targets => H -> /=.
    destruct H as [[-> _]|H]; first done. rewrite (goto_exits_block_elem _ _ H). apply orb_true_r.
  Qed.

  (** The frame of the labels ([Kpast] and [KFlabels]). *)
  Lemma labels_accepts tu tu' ρ (B : Kpred -> mpred) s ss Q K Φ :
    sub_module tu tu' ->
    (B Q ⊢ wp tu ρ (Sseq (s :: ss)) Q) ->
    denoteModule tu' -∗ accepts (goto_in (goto_exits (Sseq (s :: ss)))) Q K Φ -∗
    accepts (past s ss) (Kpast tu ρ B s ss Q) (label_frames tu' ρ s ss K) Φ.
  Proof.
    iIntros (Hsub HB) "#M HK". iIntros (rt Hrt) "H".
    have Hpass := past_exits _ _ _ Hrt.
    destruct (match rt with Goto l => is_label l (goto_targets s) | _ => false end) eqn:Hl;
      last first.
    { (* The outcome goes past the frame. *)
      iAssert (Q rt) with "[H]" as "H".
      { destruct rt as [| | | | | |l]; try by rewrite Kpast_other.
        rewrite goto_targets_head in Hl. apply orb_false_elim in Hl as [Hh Hi].
        by rewrite Kpast_goto is_label_back_goto_targets Hi Hh. }
      iAssert (WPm (Fret (Rstmt rt), K) Φ) with "[HK H]" as "H".
      { iApply ("HK" with "[%] H"). apply Hpass. by destruct rt. }
      rewrite /label_frames. destruct (goto_targets s) as [|l0 ls]; first iExact "H".
      iApply mwp_tau; last by iNext; iExact "H".
      destruct rt as [| | | | | |l]; try done. simpl in Hl |- *. by rewrite Hl. }
    (* A jump back into [s]. *)
    destruct rt as [| | | | | |l]; try done.
    have Hf : label_frames tu' ρ s ss K = KFlabels tu' ρ (goto_targets s) (s :: ss) :: K.
    { rewrite /label_frames. by destruct (goto_targets s). }
    have Ht : is_label l (block_goto_targets (s :: ss)) = true.
    { by rewrite block_goto_targets_cons is_label_app Hl. }
    rewrite Hf Kpast_goto. iApply mwp_tau; first by rewrite /= Hl. iNext.
    destruct (is_label l (back_goto_targets s ss)) eqn:Hb.
    { iApply (wp_use_exits with "M H"); first done.
      iApply (accepts_mono with "HK"). move=> [] //= l'.
      by rewrite -/(goto_exits (Sseq (Sgoto l :: s :: ss))) goto_exits_goto. }
    have Hh : is_label l (head_labels s) = true.
    { move: Hl. rewrite goto_targets_head. case: (is_label l (head_labels s)) => //= Hi.
      by rewrite (past_back _ _ _ Hrt Hi) in Hb. }
    rewrite Hh HB. iApply goto_head_sound; first done.
    by iApply (wp_use_exits with "M H HK").
  Qed.

  (** A jump into a statement ([wp_enter] and [enter_stmt]). *)
  Lemma enter_sound tu tu' ρ l s Q K Φ :
    sub_module tu tu' -> is_label l (goto_targets s) = true ->
    denoteModule tu' -∗ wp_enter tu ρ l s Q -∗ accepts (goto_in (goto_exits s)) Q K Φ -∗
    WPm (enter_stmt tu' ρ l s K) Φ.
  Proof.
    move=> Hsub.
    revert Q K. induction s as
      [ss| |init decl test thn IHthn els IHels| |decl test body IH|init decl test incr body IH
      |body IH test|init decl test body IH| | | | | | | |attrs s IH| |l' s IH| | |] => Q K Hl;
      try done; iIntros "#M H HK".
    - iApply (wp_use_exits with "M H"); first done.
      iApply (accepts_mono with "HK"). move=> [] //= l'. by rewrite -(goto_exits_goto _ l' _ Hl).
    - cbn [goto_targets] in Hl. destruct (header_can_enter init decl) eqn:Hh; last done.
      destruct decl; first by destruct init.
      iAssert (accepts (goto_in (labels_app (goto_exits thn) (goto_exits els))) Q K Φ) with "[HK]" as "HK".
      { iApply (accepts_mono with "HK") => rt Hrt. cbn [goto_exits]. rewrite Hh.
        exact: goto_in_app_r Hrt. }
      rewrite is_label_app in Hl. cbn [wp_enter enter_stmt].
      destruct (is_label l (goto_targets thn)) eqn:Ht.
      + iApply (IHthn with "M H"); first done. iApply (accepts_mono with "HK").
        apply goto_in_app_l.
      + iApply (IHels with "M H"); first done. iApply (accepts_mono with "HK").
        apply goto_in_app_r.
    - destruct decl; first done. iApply (IH with "M H"); first done.
      by iApply (loop_accepts _ _ _ (Swhile None test body) with "M HK").
    - cbn [goto_targets] in Hl. destruct (header_can_enter init decl) eqn:Hh; last done.
      destruct decl; first by destruct init.
      iApply (IH with "M H"); first done. iApply (for_incr_accepts with "M"); first done.
      iApply (loop_accepts _ _ _ (Sfor None None test incr body) with "M"); [done..|].
      iApply (accepts_mono with "HK") => rt Hrt. cbn [goto_exits]. rewrite Hh.
      exact: goto_in_app_r Hrt.
    - iApply (IH with "M H"); first done. by iApply (do_test_accepts _ _ _ body with "M HK").
    - cbn [goto_targets] in Hl. destruct (header_can_enter init decl) eqn:Hh; last done.
      destruct decl; first by destruct init.
      iApply (IH with "M H"); first done. iApply switch_accepts.
      iApply (accepts_mono with "HK") => rt [Hrt _]. cbn [goto_exits]. rewrite Hh.
      exact: goto_in_app_r Hrt.
    - cbn [goto_targets] in Hl. destruct (is_decl s); first done. by iApply (IH with "M H").
    - rewrite /= -/(is_label l (goto_targets s)) in Hl. cbn [wp_enter enter_stmt].
      case_bool_decide; first by iApply (wp_use_exits with "M H").
      by iApply (IH with "M H").
  Qed.

  (** The search of the logic ([jump_to]) finds each target of a block. *)
  Lemma jump_to_targets tu ρ l ss : forall k,
    is_label l (block_goto_targets ss) = true -> is_Some (jump_to tu ρ l ss k).
  Proof.
    induction ss as [|s ss IH] => k; first done.
    rewrite block_goto_targets_cons is_label_app jump_to_cons goto_targets_head
      has_label_head_labels => Hl.
    destruct (is_label l (head_labels s)); first by eexists.
    destruct (stmt_decl s) as [ds|] eqn:Hd.
    - rewrite decl_inner_goto_targets in Hl; last by rewrite /is_decl Hd.
      rewrite /goto_can_skip Hd in Hl.
      destruct (forallb vardecl_no_init ds) => //=. simpl in Hl. rewrite Hl. by eexists.
    - destruct (is_label l (inner_goto_targets s)); first by eexists.
      apply IH. by destruct (goto_can_skip s).
  Qed.

  (** ** Blocks

      The block of the machine ([plan_block]) agrees with [wp_block], and its
      jump forward ([jump_block]) agrees with [jump_to]. The two proofs are one
      induction on the statements of the block. *)
  Definition block_ok (tu tu' : translation_unit) (ss : list Stmt) : Prop :=
    forall ρ Q K Φ,
      denoteModule tu' -∗ wp_block tu ρ ss Q -∗
      accepts (goto_in (goto_exits (Sseq ss))) Q K Φ -∗
      WPm (Fblock tu' ρ ss, K) Φ.

  Definition jump_ok (tu tu' : translation_unit) (ss : list Stmt) : Prop :=
    forall ρ l k K Φ,
      match jump_to tu ρ l ss k , jump_block tu' ρ l ss K with
      | Some P , Some c =>
          ⊢ denoteModule tu' -∗ P -∗ accepts (goto_in (goto_exits (Sseq ss))) k K Φ -∗ WPm c Φ
      | None , None => True
      | _ , _ => False
      end.

  (** The rule [wp_seq], from [block_ok]. *)
  Lemma block_ok_seq tu ss :
    (forall tu', sub_module tu tu' -> block_ok tu tu' ss) ->
    forall ρ Q, wp_block tu ρ ss Q ⊢ wp tu ρ (Sseq ss) Q.
  Proof.
    intros Hok ρ Q. rewrite wp_unseal.
    iIntros "H" (tu' Hsub) "#M". iIntros (K Φ) "HK". wp_tau.
    by iApply (Hok tu' Hsub with "M H").
  Qed.

  (** After a statement of the block ([Kblock] and [KFseq]). *)
  Lemma seq_accepts tu tu' ρ s ss k K Φ :
    block_ok tu tu' ss -> jump_ok tu tu' ss ->
    denoteModule tu' -∗ accepts (past s ss) k K Φ -∗
    accepts (goto_in (goto_exits s)) (Kblock tu ρ ss k) (KFseq tu' ρ ss :: K) Φ.
  Proof.
    iIntros (Hb Hj) "#M HK". iIntros (rt Hrt) "H".
    iAssert (accepts (past s ss) k K Φ ∧
             accepts (goto_in (goto_exits (Sseq ss))) k K Φ)%I with "[HK]" as "HK".
    { iSplit; first iExact "HK". iApply (accepts_mono with "HK").
      move=> [] //= l' ?. by right. }
    destruct rt as [| | |p|x p| |l].
    1: { rewrite Kblock_normal. wp_tau. iDestruct "HK" as "[_ HK]".
         by iApply (Hb with "M H HK"). }
    1-5: iDestruct "HK" as "[HK _]"; wp_tau; by iApply ("HK" with "[%] H").
    rewrite Kblock_goto_jump. specialize (Hj ρ l k K Φ).
    destruct (jump_to tu ρ l ss k) as [P|] eqn:HP.
    - destruct (jump_block tu' ρ l ss K) as [c|] eqn:Hc; last done.
      iApply mwp_tau; first by rewrite /= Hc. iNext. iDestruct "HK" as "[_ HK]".
      by iApply (Hj with "M H HK").
    - destruct (jump_block tu' ρ l ss K) as [c|] eqn:Hc; first done.
      iApply mwp_tau; first by rewrite /= Hc. iNext. iDestruct "HK" as "[HK _]".
      iApply ("HK" with "[%] H"). left. split; first done.
      destruct (is_label l (block_goto_targets ss)) eqn:Hl => //.
      have [P HP'] := jump_to_targets tu ρ l ss k Hl. by rewrite HP in HP'.
  Qed.

  Lemma block_sound tu ss : forall tu', sub_module tu tu' -> block_ok tu tu' ss /\ jump_ok tu tu' ss.
  Proof.
    induction ss as [|s ss IH] => tu' Hsub.
    { split; last done. iIntros (ρ Q K Φ) "#M H HK". rewrite wp_block_unfold.
      iMod "H". wp_tau. iMod "H". by iApply ("HK" $! Normal with "[//] H"). }
    have Hb : forall tu', sub_module tu tu' -> block_ok tu tu' (s :: ss).
    { clear tu' Hsub. intros tu' Hsub. destruct (IH tu' Hsub) as [IHb IHj].
      iIntros (ρ Q K Φ) "#M H HK". rewrite wp_block_unfold.
      iDestruct (labels_accepts _ _ _ (wp tu ρ (Sseq (s :: ss))) with "M HK") as "HK"; [done..|].
      rewrite /wp_block_head. destruct (stmt_decl s) as [ds|] eqn:Hd.
      - iApply mwp_tau; first by rewrite /= Hd. iNext.
        iApply (decls_sound with "M H"); first done.
        iIntros (ρ' free free' Hfree) "H".
        have Hfree' : free ≡ free' by rewrite Hfree right_id.
        iMod "H". wp_tau. iMod "H".
        iApply (IHb with "M H"). iApply (scope_accepts with "M"); [done..|].
        iApply (accepts_mono with "HK"). move=> [] //= l ?. by right.
      - iMod "H". iApply mwp_tau; first by rewrite /= Hd. iNext. iMod "H".
        iApply (wp_use_exits with "M H"); first done.
        iApply (seq_accepts with "M"); [done..|].
        iIntros (rt Hrt) "H". rewrite monPred_at_fupd. iMod "H". by iApply ("HK" with "[//]"). }
    split; first exact: Hb. destruct (IH tu' Hsub) as [IHb IHj].
    intros ρ l k K Φ. rewrite jump_to_cons has_label_head_labels. cbn [jump_block].
    have HB := block_ok_seq _ _ Hb.
    destruct (is_label l (head_labels s)).
    { iIntros "#M H HK". wp_tau. by iApply (Hb with "M H HK"). }
    destruct (stmt_decl s) as [ds|] eqn:Hd.
    - destruct (_ && _) eqn:Hl; last done. apply andb_prop in Hl as [_ Hl].
      iIntros "#M H HK". iApply (wp_use_exits with "M H"); first done.
      iDestruct (labels_accepts _ _ _ (wp_block tu ρ (s :: ss)) with "M HK") as "HK"; [done..|].
      iApply (accepts_mono with "HK"). move=> [] //= l' Hl'. right.
      by rewrite -(goto_exits_decl_goto _ l' ds _ Hl).
    - destruct (is_label l (inner_goto_targets s)) eqn:Hi.
      + iIntros "#M H HK". iApply (enter_sound with "M H"); first done.
        { by rewrite goto_targets_head Hi orb_true_r. }
        iApply (seq_accepts with "M"); [done..|].
        by iApply (labels_accepts _ _ _ (wp_block tu ρ (s :: ss)) with "M HK").
      + specialize (IHj ρ l (Kpast tu ρ (wp_block tu ρ (s :: ss)) s ss k)
                       (label_frames tu' ρ s ss K) Φ).
        destruct (jump_to tu ρ l ss _), (jump_block tu' ρ l ss _); try done.
        iIntros "#M H HK". iApply (IHj with "M H").
        iDestruct (labels_accepts _ _ _ (wp_block tu ρ (s :: ss)) with "M HK") as "HK"; [done..|].
        iApply (accepts_mono with "HK"). move=> [] //= l' ?. by right.
  Qed.

  Lemma wp_seq : RULE (@S_rules.wp_seq).
  Proof.
    intros tu ρ Q ss. apply block_ok_seq => tu' Hsub. by apply block_sound.
  Qed.

  (** ** Loops *)

  Lemma wp_while_unroll : RULE (@S_rules.wp_while_unroll).
  Proof.
    intros tu ρ decl test body Q. rewrite /while_unroll wp_unseal.
    iIntros "H" (tu' Hsub) "#M". iIntros (K Φ) "HK".
    wp_tau. iApply (wp_use_exits with "M [H]"); [done|by rewrite wp_unseal|].
    iApply (accepts_mono (goto_in (goto_exits (Swhile decl test body)))).
    { move=> rt. exact: goto_in_while. }
    rewrite -wp_unseal. by iApply (loop_accepts with "M HK").
  Qed.

  Lemma wp_do_unroll : RULE (@S_rules.wp_do_unroll).
  Proof.
    intros tu ρ body test Q. rewrite wp_unseal.
    iIntros "H" (tu' Hsub) "#M". iIntros (K Φ) "HK".
    wp_tau. rewrite -wp_unseal. iApply (wp_use_exits with "M H"); first done.
    by iApply (do_test_accepts _ _ _ body with "M HK").
  Qed.

  (** One iteration of a <<for>> loop ([for_body_unroll] and [for_body]). *)
  Lemma for_body_sound tu tu' ρ test incr body (Q : Kpred) K Φ :
    sub_module tu tu' ->
    denoteModule tu' -∗ for_body_unroll tu ρ test incr body Q -∗
    accepts (goto_in (goto_exits body)) Q K Φ -∗
    WPm (Fexec tu' ρ (for_body test body), KFfor tu' ρ incr :: K) Φ.
  Proof.
    iIntros (Hsub) "#M H HK".
    iDestruct (for_incr_accepts _ _ ρ incr with "M HK") as "HK"; first done.
    iAssert (accepts (goto_in (goto_exits (for_body test body)))
               (Kfor_incr tu ρ incr Q) (KFfor tu' ρ incr :: K) Φ) with "[HK]" as "HK".
    { iApply (accepts_mono with "HK"). exact: goto_in_for_body. }
    destruct test; by iApply (wp_use_exits with "M H HK").
  Qed.

  Lemma wp_for_unroll : RULE (@S_rules.wp_for_unroll).
  Proof.
    intros tu ρ decl test incr body Q. rewrite /for_unroll wp_unseal.
    iIntros "H" (tu' Hsub) "#M". iIntros (K Φ) "HK". rewrite -wp_unseal.
    iDestruct (loop_accepts _ _ _ (Sfor None decl test incr body) with "M HK") as "HK";
      [done..|].
    destruct decl as [d|].
    - wp_tau. iApply (decl_sound with "M H"); first done.
      iIntros (ρ' free) "H". wp_tau.
      iApply (for_body_sound with "M H"); first done.
      by iApply (scope_accepts with "M HK").
    - wp_tau. by iApply (for_body_sound with "M H HK").
  Qed.

  Lemma wp_for_init : RULE (@S_rules.wp_for_init).
  Proof.
    intros tu ρ init decl test incr body Q. rewrite wp_unseal.
    iIntros "H" (tu' Hsub) "#M". iIntros (K Φ) "HK".
    wp_tau. iApply ("H" $! tu' with "[//] M").
    iIntros (rt Hrt) "Q". iApply ("HK" with "[%] Q"). exact: goto_in_for_init Hrt.
  Qed.

  (** ** Labels *)

  Lemma wp_labeled : RULE (@S_rules.wp_labeled).
  Proof.
    intros tu ρ l s Q. rewrite wp_unseal.
    iIntros "H" (tu' Hsub) "#M". iIntros (K Φ) "HK".
    wp_tau. iApply ("H" $! tu' with "[//] M").
    iIntros (rt Hrt) "Q". iApply ("HK" with "[%] Q"). exact: may_exit_goto Hrt.
  Qed.

  (** The machine loops only if it does not find the label ([goto_found]). The
      loop hides nothing: the stack accepts the outcome [Goto l] in both
      cases. *)
  Lemma wp_goto : RULE (@S_rules.wp_goto).
  Proof.
    intros tu ρ l Q. rewrite wp_unseal.
    iIntros "H" (tu' Hsub) "#M". iIntros (K Φ) "HK".
    iAssert (▷ WPm (Fret (Rstmt (Goto l)), K) Φ)%I with "[HK H]" as "H".
    { iNext. iApply ("HK" with "[%] H"). by rewrite /= bool_decide_true. }
    destruct (goto_found l K) eqn:Hl; last by iApply mwp_loop; rewrite /= Hl.
    iApply mwp_tau; [by rewrite /= Hl|iExact "H"].
  Qed.

  Lemma wp_case : RULE (@S_rules.wp_case).
  Proof.
    intros tu ρ sb Q. rewrite wp_unseal.
    iIntros "H" (tu' Hsub) "#M". iIntros (K Φ) "HK".
    wp_tau. by iApply ("HK" $! Normal with "[//] H").
  Qed.

  Lemma wp_default : RULE (@S_rules.wp_default).
  Proof.
    intros tu ρ Q. rewrite wp_unseal.
    iIntros "H" (tu' Hsub) "#M". iIntros (K Φ) "HK".
    wp_tau. by iApply ("HK" $! Normal with "[//] H").
  Qed.

  (** ** <<return>> with a value *)

  Lemma wp_return : RULE (@S_rules.wp_return).
  Proof.
    intros tu ρ e Q. rewrite wp_unseal.
    iIntros "H" (tu' Hsub) "#M". iIntros (K Φ) "HK".
    (* The machine does not copy the result object: the case of [pass_copy]
       without a copy. *)
    set e' := match e with Eandclean e => e | e => e end.
    iAssert (Forall p, wp_initialize tu ρ (get_return_type ρ) p e'
               (fun frees => interp tu frees (|> Q (ReturnVal p))))%I with "[H]" as "H".
    { iIntros (p). iSpecialize ("H" $! p). iRevert "H".
      iApply wp_initialize_frame; first done.
      iIntros (free) "H". iApply (pass_copy_elim with "H"). }
    destruct (scalar_type (get_return_type ρ)) as [[ty c]|] eqn:Hst;
      last by iApply (return_other_sound with "M H HK").
    iApply mwp_alloc; first by rewrite /= Hst. iIntros "!>" (p) "Hp".
    iSpecialize ("H" $! p).
    iApply (initialize_sound with "M H [Hp]"); first done.
    { iIntros (ty' c' Hst'). rewrite Hst in Hst'. simplify_eq. iExact "Hp". }
    iIntros (free) "H". wp_tau.
    iApply (interp_sound with "M H"); first done.
    iIntros "Q". wp_tau. iApply ("HK" with "[%] Q"). by exists p.
  Qed.

  (** The machine does not support the named return value optimization:
      it loops on [Sreturn_nrvo]. *)
  Lemma wp_return_nrvo : RULE (@S_rules.wp_return_nrvo).
  Proof.
    intros tu ρ x e Q. rewrite wp_unseal.
    iIntros "_" (tu' Hsub) "_". iIntros (K Φ) "_". by iApply mwp_loop.
  Qed.

End with_cpp.

End stmt_sound_F.
