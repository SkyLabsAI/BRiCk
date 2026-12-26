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

(** The outcomes that are not [Goto]. The machine does not support <<goto>>:
    no statement exits with [Goto]. *)
Definition not_goto (rt : ReturnType) : Prop :=
  match rt with
  | Goto _ => False
  | _ => True
  end.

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
    iIntros (rt _) "Q". by iApply ("HK" with "[//] Q").
  Qed.

  Lemma wp_expr : RULE (@S_rules.wp_expr).
  Proof.
    intros tu ρ e Q. rewrite wp_unseal.
    iIntros "H" (tu' Hsub) "#M". iIntros (K Φ) "HK".
    wp_tau. iApply (discard_sound with "M H"); first done.
    iIntros (free) "H". wp_tau.
    iApply (interp_sound with "M H"); first done.
    iIntros "Q". wp_tau. by iApply ("HK" with "[//] Q").
  Qed.

  (** ** <<if>> *)

  Lemma wp_if : RULE (@S_rules.wp_if).
  Proof.
    intros tu ρ init decl e thn els Q. rewrite wp_unseal.
    iIntros "H" (tu' Hsub) "#M". iIntros (K Φ) "HK".
    destruct (pre_stmt init decl) as [ss|] eqn:Hpre.
    - iApply mwp_tau; first by rewrite /= Hpre. iNext.
      iApply ("H" $! tu' with "[//] M").
      iIntros (rt _) "Q". by iApply ("HK" with "[//] Q").
    - iApply mwp_tau; first by rewrite /= Hpre. iNext.
      rewrite wp_operand_unseal.
      iApply ("H" $! tu' with "[//] M"). iIntros (v free) "_ H". iIntros (w Hw).
      destruct (is_true v) as [c|] eqn:Hc; last by iDestruct (ERROR_elim with "H") as "[]".
      iApply truth_sound; [reflexivity|exact Hw|exact Hc|]. iNext.
      iApply (interp_sound with "M H"); first done.
      iIntros "H". wp_tau.
      destruct c; iApply ("H" $! tu' with "[//] M");
        iIntros (rt _) "Q"; by iApply ("HK" with "[//] Q").
  Qed.

  (** ** Blocks *)

  (** [Klabels] changes only the outcome [Goto]. *)
  Lemma Klabels_not_goto (B : Kpred -> mpred) s (Q : Kpred) rt :
    not_goto rt -> Klabels B s Q rt ⊢ Q rt.
  Proof.
    move=> Hrt. rewrite /Klabels. destruct (head_labels s) => //.
    rewrite Kagain_eq /Klabel. by destruct rt.
  Qed.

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
    destruct d as [x qty init| | |]; try by iApply mwp_loop.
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

  (** The block of the machine ([plan_block]) agrees with [wp_block]. No
      statement of the machine exits with [Goto] or [ReturnNRVO]: [KFseq]
      and [KFscope] loop on [Goto], and [KFscope] loops on [ReturnNRVO].
      Thus, the stack must accept only the outcomes [not_goto]. *)
  Lemma block_sound tu tu' ρ ss Q K Φ :
    sub_module tu tu' ->
    denoteModule tu' -∗ wp_block tu ρ ss Q -∗
    (∀ rt, [| not_goto rt |] -∗ Q rt -∗ WPm (Fret (Rstmt rt), K) Φ) -∗
    WPm (Fblock tu' ρ ss, K) Φ.
  Proof.
    move=> Hsub. elim: ss ρ Q K => [|s ss IH] ρ Q K; iIntros "#M H HK";
      rewrite wp_block_unfold.
    - iMod "H". wp_tau. iMod "H". by iApply ("HK" $! Normal with "[//] H").
    - rewrite /wp_block_head. destruct (stmt_decl s) as [ds|] eqn:Hd.
      + iApply mwp_tau; first by rewrite /= Hd. iNext.
        iApply (decls_sound with "M H"); first done.
        iIntros (ρ' free free' Hfree) "H".
        have Hfree' : free ≡ free' by rewrite Hfree right_id.
        iMod "H". wp_tau. iMod "H".
        iApply (IH with "M H"). iIntros (rt Hrt) "H".
        destruct rt as [| | |p|x p| |l]; try by iApply mwp_loop.
        all: wp_tau; rewrite /= (interp_free _ _ _ _ Hfree').
        all: iApply (interp_sound with "M H"); first done.
        all: iIntros "Q"; wp_tau; iApply ("HK" with "[//]").
        all: by iApply (Klabels_not_goto with "Q").
      + iMod "H". iApply mwp_tau; first by rewrite /= Hd. iNext. iMod "H".
        rewrite wp_unseal.
        iApply ("H" $! tu' with "[//] M"). iIntros (rt _) "H".
        destruct rt as [| | |p|x p| |l]; simpl; last by iApply mwp_loop.
        { wp_tau. iApply (IH with "M H"). iIntros (rt Hrt) "H".
          rewrite monPred_at_fupd. iMod "H". iApply ("HK" with "[//]").
          by iApply (Klabels_not_goto with "H"). }
        all: wp_tau; rewrite monPred_at_fupd; iMod "H".
        all: iApply ("HK" with "[%] [H]"); [done|by iApply (Klabels_not_goto with "H")].
  Qed.

  Lemma wp_seq : RULE (@S_rules.wp_seq).
  Proof.
    intros tu ρ Q ss. rewrite wp_unseal.
    iIntros "H" (tu' Hsub) "#M". iIntros (K Φ) "HK".
    wp_tau. iApply (block_sound with "M H"); first done.
    iIntros (rt _) "Q". by iApply ("HK" with "[//] Q").
  Qed.
  (** ** Loops *)

  (** The outcome of one iteration of a loop ([Kloop] and [KFloop]). *)
  Lemma loop_ret_sound tu tu' ρ s (Q : Kpred) K Φ rt :
    sub_module tu tu' -> (forall rt, may_exit s rt) ->
    denoteModule tu' -∗
    (∀ rt, [| may_exit s rt |] -∗ Q rt -∗ WPm (Fret (Rstmt rt), K) Φ) -∗
    Kloop (|> wp_m tu ρ s Q) Q rt -∗
    WPm (Fret (Rstmt rt), KFloop tu' ρ s :: K) Φ.
  Proof.
    iIntros (Hsub Hs) "#M HK H".
    destruct rt as [| | |p|x p| |l]; simpl; wp_tau.
    1,3: by iApply ("H" $! tu' with "[//] M HK").
    all: iApply ("HK" with "[%] H"); apply Hs.
  Qed.

  Lemma wp_while_unroll : RULE (@S_rules.wp_while_unroll).
  Proof.
    intros tu ρ decl test body Q. rewrite /while_unroll wp_unseal.
    iIntros "H" (tu' Hsub) "#M". iIntros (K Φ) "HK".
    wp_tau. iApply ("H" $! tu' with "[//] M"). iIntros (rt _) "Q".
    iApply (loop_ret_sound _ _ _ (Swhile decl test body) with "M HK Q"); [done|by move=> ?].
  Qed.

  (** The test of a <<do>> loop ([do_unroll] and [KFdo]). *)
  Lemma do_test_sound tu tu' ρ body test (Q : Kpred) K Φ :
    sub_module tu tu' ->
    denoteModule tu' -∗
    wp_test tu ρ test (fun c free => interp tu free
      (if c then |> wp_m tu ρ (Sdo body test) Q else Q Normal)) -∗
    (∀ rt, [| may_exit (Sdo body test) rt |] -∗ Q rt -∗ WPm (Fret (Rstmt rt), K) Φ) -∗
    WPm (Feval VCo tu' ρ test,
         KFif (type_of test) tu' ρ Scontinue Sbreak :: KFloop tu' ρ (Sdo body test) :: K) Φ.
  Proof.
    iIntros (Hsub) "#M H HK". rewrite /wp_test wp_operand_unseal.
    iApply ("H" $! tu' with "[//] M"). iIntros (v free) "_ H". iIntros (w Hw).
    destruct (is_true v) as [c|] eqn:Hc; last by iDestruct (ERROR_elim with "H") as "[]".
    iApply truth_sound; [reflexivity|exact Hw|exact Hc|]. iNext.
    iApply (interp_sound with "M H"); first done.
    iIntros "H". destruct c; wp_tau; wp_tau; wp_tau.
    - iApply ("H" $! tu' with "[//] M HK").
    - by iApply ("HK" with "[//] H").
  Qed.

  Lemma wp_do_unroll : RULE (@S_rules.wp_do_unroll).
  Proof.
    intros tu ρ body test Q. rewrite /do_unroll wp_unseal.
    iIntros "H" (tu' Hsub) "#M". iIntros (K Φ) "HK".
    wp_tau. iApply ("H" $! tu' with "[//] M"). iIntros (rt _) "H".
    destruct rt as [| | |p|x p| |l]; simpl; wp_tau.
    1,3: by iApply (do_test_sound with "M H HK").
    all: wp_tau; by iApply ("HK" with "[//] H").
  Qed.

  (** The increment of a <<for>> loop ([for_body_unroll] and [KFfor]). *)
  Lemma for_incr_sound tu tu' ρ incr (Q : Kpred) K Φ rt :
    sub_module tu tu' -> rt = Normal \/ rt = Continue ->
    denoteModule tu' -∗
    match incr with
    | None => Q Normal
    | Some incr => wp_discard tu ρ incr (fun free => interp tu free (Q Normal))
    end -∗
    (∀ rt, Q rt -∗ WPm (Fret (Rstmt rt), K) Φ) -∗
    WPm (Fret (Rstmt rt), KFfor tu' ρ incr :: K) Φ.
  Proof.
    iIntros (Hsub Hrt) "#M H HK".
    destruct incr as [e|]; last by destruct Hrt as [->| ->]; wp_tau; iApply "HK".
    destruct Hrt as [->| ->]; wp_tau;
      (iApply (discard_sound with "M H"); first done);
      iIntros (free) "H"; wp_tau;
      (iApply (interp_sound with "M H"); first done);
      iIntros "Q"; wp_tau; by iApply "HK".
  Qed.

  (** One iteration of a <<for>> loop ([for_body_unroll] and [for_body]). *)
  Lemma for_body_sound tu tu' ρ test incr body (Q : Kpred) K Φ :
    sub_module tu tu' ->
    denoteModule tu' -∗ for_body_unroll tu ρ test incr body Q -∗
    (∀ rt, Q rt -∗ WPm (Fret (Rstmt rt), K) Φ) -∗
    WPm (Fexec tu' ρ (for_body test body), KFfor tu' ρ incr :: K) Φ.
  Proof.
    iIntros (Hsub) "#M H HK". rewrite /for_body_unroll wp_unseal.
    destruct test; cbn [for_body]; iApply ("H" $! tu' with "[//] M"); iIntros (rt _) "H";
      destruct rt as [| | |p|x p| |l]; simpl;
      try (iApply (for_incr_sound with "M H HK"); [done|by eauto]);
      wp_tau; by iApply "HK".
  Qed.

  Lemma wp_for_unroll : RULE (@S_rules.wp_for_unroll).
  Proof.
    intros tu ρ decl test incr body Q. rewrite /for_unroll wp_unseal.
    iIntros "H" (tu' Hsub) "#M". iIntros (K Φ) "HK".
    destruct decl as [d|].
    - wp_tau. iApply (decl_sound with "M H"); first done.
      iIntros (ρ' free) "H". wp_tau.
      iApply (for_body_sound with "M H"); first done.
      iIntros (rt) "H".
      destruct rt as [| | |p|x p| |l]; try by iApply mwp_loop.
      all: wp_tau; rewrite /=.
      all: iApply (interp_sound with "M H"); first done.
      all: iIntros "H"; iApply mwp_tau; [done|iApply bi.later_intro].
      all: iApply (loop_ret_sound _ _ _ (Sfor None _ test incr body) with "M HK [H]");
        [done|by move=> ?|simpl; iExact "H"].
    - wp_tau. iApply (for_body_sound with "M H"); first done.
      iIntros (rt) "H". iApply (loop_ret_sound _ _ _ (Sfor None _ test incr body) with "M HK H"); [done|by move=> ?].
  Qed.

  Lemma wp_for_init : RULE (@S_rules.wp_for_init).
  Proof.
    intros tu ρ init decl test incr body Q. rewrite wp_unseal.
    iIntros "H" (tu' Hsub) "#M". iIntros (K Φ) "HK".
    wp_tau. iApply ("H" $! tu' with "[//] M").
    iIntros (rt _) "Q". by iApply ("HK" with "[//] Q").
  Qed.

  (** ** Labels and <<switch>> *)

  Lemma wp_labeled : RULE (@S_rules.wp_labeled).
  Proof.
    intros tu ρ l s Q. rewrite wp_unseal.
    iIntros "H" (tu' Hsub) "#M". iIntros (K Φ) "HK".
    wp_tau. iApply ("H" $! tu' with "[//] M").
    iIntros (rt _) "Q". by iApply ("HK" with "[//] Q").
  Qed.

  (** The machine does not support <<goto>>: it loops on [Sgoto]. *)
  Lemma wp_goto : RULE (@S_rules.wp_goto).
  Proof.
    intros tu ρ l Q. rewrite wp_unseal.
    iIntros "_" (tu' Hsub) "_". iIntros (K Φ) "_". by iApply mwp_loop.
  Qed.

  Lemma wp_case : RULE (@S_rules.wp_case).
  Proof.
    intros tu ρ sb Q. rewrite wp_unseal.
    iIntros "H" (tu' Hsub) "#M". iIntros (K Φ) "HK".
    wp_tau. by iApply ("HK" with "[//] H").
  Qed.

  Lemma wp_default : RULE (@S_rules.wp_default).
  Proof.
    intros tu ρ Q. rewrite wp_unseal.
    iIntros "H" (tu' Hsub) "#M". iIntros (K Φ) "HK".
    wp_tau. by iApply ("HK" with "[//] H").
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
