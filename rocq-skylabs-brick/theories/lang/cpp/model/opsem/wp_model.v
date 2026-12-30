(*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)

(** * A model of the weakest preconditions of BRiCk

This file is a port to Rocq of [BRiCk/Model/Wp.lean] of
<https://github.com/SkyLabsAI/brick-lean>.

Each weakest precondition of BRiCk ([wp_operand], [wp_lval], [wp], ...) is
the Iris weakest precondition of the machine ([machine.v]) at a stack
boundary: for each stack [K] that accepts the results that the postcondition
permits, the machine is safe when it runs the term on [K].

The weakest preconditions of the machine are in [iProp]. The predicates of
BRiCk are in [mpred] (a [monPred]). Thus, the definitions embed the Iris
weakest precondition ([WPm]). *)

Require Import iris.program_logic.weakestpre.
Require Import iris.program_logic.lifting.
Require Import skylabs.iris.extra.proofmode.proofmode.

Require Import skylabs.lang.cpp.logic.
Require Import skylabs.lang.cpp.logic.builtins.
Require Import skylabs.lang.cpp.logic.atomics.
Require Import skylabs.lang.cpp.model.opsem.machine.
Require Import skylabs.lang.cpp.model.opsem.state_interp.

#[local] Set Printing Coercions.

Section with_cpp.
  Context `{!cpp_logic thread_info Σ} {σ : genv} {MM : MachineMem} {SI : StateInterp σ}.

  #[local] Notation iWP c Φ :=
    (iris.bi.weakestpre.wp (PROP:=iProp Σ) (Wp:=@wp' _ _ _ opsem_irisGS)
       NotStuck ⊤ (c : language.expr (cpp_lang σ)) Φ) (only parsing).

  (** The weakest precondition of the machine, in [mpred]. *)
  Definition WPm (c : cfg) (Φ : res -> iProp Σ) : mpred := ⎡ iWP c Φ ⎤.
  #[global] Typeclasses Opaque WPm.

  (** ** Lifting lemmas *)

  Lemma to_val_plan c :
    plan σ c <> Avalue -> language.to_val (c : language.expr (cpp_lang σ)) = None.
  Proof. by destruct c as [[] []]. Qed.

  Lemma wp_lift_plan c Φ :
    plan σ c <> Avalue ->
    (∀ m, mem_interp m ={⊤,∅}=∗
       ⌜exists c' m', mstep σ c m c' m'⌝ ∗
       ▷ ∀ c' m', ⌜mstep σ c m c' m'⌝ ={∅,⊤}=∗ mem_interp m' ∗ iWP c' Φ)
    ⊢ iWP c Φ.
  Proof.
    iIntros (Hp) "H". iApply wp_lift_step; first exact: to_val_plan.
    iIntros (m ns κ κs nt) "Hm". iMod ("H" with "Hm") as "[%Hred H]". iModIntro.
    iSplit.
    { iPureIntro. destruct Hred as (c' & m' & Hs). by exists [], c', m', []. }
    iIntros "!>" (c' m' efs (-> & -> & Hs)) "_".
    iMod ("H" $! c' m' with "[//]") as "[$ $]". iModIntro. by rewrite big_sepL_nil.
  Qed.

  Lemma mwp_lift c Φ :
    plan σ c <> Avalue ->
    (∀ m, ⎡mem_interp m⎤ ={⊤,∅}=∗
       ⌜exists c' m', mstep σ c m c' m'⌝ ∗
       ▷ ∀ c' m', ⌜mstep σ c m c' m'⌝ ={∅,⊤}=∗ ⎡mem_interp m'⎤ ∗ WPm c' Φ)
    ⊢ WPm c Φ.
  Proof.
    intros Hp. rewrite /WPm. iStartProof (iProp _). iIntros (i) "H".
    iApply wp_lift_plan; first done.
    iIntros (m) "Hm". iMod ("H" $! m with "[Hm]") as "[% H]"; first done.
    iModIntro. iSplit; first done.
    iIntros "!>" (c' m' Hs). iMod ("H" $! c' m' with "[//]") as "[$ $]". done.
  Qed.

  Lemma mwp_fupd c Φ : (|={⊤}=> WPm c Φ) ⊢ WPm c Φ.
  Proof. rewrite /WPm -embed_fupd. f_equiv.
    exact: (@iris.program_logic.weakestpre.fupd_wp _ _ _ opsem_irisGS).
  Qed.

  (** The fancy update of [mpred] uses [cpp_has_inv], and the instances of
      Iris for [WP] use [iris_invGS]. These are convertible, but the instance
      resolution does not see that. Thus, [iMod] needs this instance. *)
  #[global] Instance elim_modal_fupd_WPm p c P Φ :
    ElimModal True p false (|={⊤}=> P) P (WPm c Φ) (WPm c Φ).
  Proof.
    by rewrite /ElimModal bi.intuitionistically_if_elim fupd_frame_r
      bi.wand_elim_r mwp_fupd.
  Qed.

  (** A step that does not change the memory. *)
  Lemma mwp_lift_nomem c Φ :
    plan σ c <> Avalue ->
    (∀ m, ⎡mem_interp m⎤ -∗
       ⌜(exists c', mstep σ c m c' m) /\ forall c' m', mstep σ c m c' m' -> m' = m⌝) ∧
    ▷ (∀ m c', ⌜mstep σ c m c' m⌝ -∗ ⎡mem_interp m⎤ -∗ ⎡mem_interp m⎤ ∗ WPm c' Φ)
    ⊢ WPm c Φ.
  Proof.
    iIntros (Hp) "H". iApply mwp_lift; first done.
    iIntros (m) "Hm".
    iAssert ⌜(exists c', mstep σ c m c' m) /\
             forall c' m', mstep σ c m c' m' -> m' = m⌝%I as %[[c0 Hc0] Hm].
    { iDestruct "H" as "[H _]". iApply ("H" with "Hm"). }
    iApply fupd_mask_intro; first set_solver. iIntros "Hclose".
    iSplit; first by eauto.
    iDestruct "H" as "[_ H]". iIntros "!>" (c' m' Hs).
    have ? := Hm _ _ Hs; subst m'.
    iMod "Hclose" as "_". iModIntro. iApply ("H" with "[//] Hm").
  Qed.

  Lemma mwp_tau c c' Φ : plan σ c = Atau c' -> ▷ WPm c' Φ ⊢ WPm c Φ.
  Proof.
    iIntros (Hp) "H". iApply mwp_lift_nomem; first by rewrite Hp.
    iSplit.
    { iIntros (m) "_ !%". rewrite /mstep Hp /=. split; [by eauto|]. by move=> ?? []. }
    iIntros "!>" (m c1). rewrite /mstep Hp /=. iIntros ([-> _]) "$". done.
  Qed.

  Lemma mwp_choice c c1 c2 Φ :
    plan σ c = Achoice c1 c2 -> ▷ (WPm c1 Φ ∧ WPm c2 Φ) ⊢ WPm c Φ.
  Proof.
    iIntros (Hp) "H". iApply mwp_lift_nomem; first by rewrite Hp.
    iSplit.
    { iIntros (m) "_ !%". rewrite /mstep Hp /=. split; [by eauto|]. by move=> ?? []. }
    iIntros "!>" (m c'). rewrite /mstep Hp /=. iIntros ([[->| ->] _]) "$".
    - by iDestruct "H" as "[H _]".
    - by iDestruct "H" as "[_ H]".
  Qed.

  Lemma mwp_pure c P Φ :
    plan σ c = Apure P -> (exists c', P c') ->
    ▷ (∀ c', [| P c' |] -∗ WPm c' Φ) ⊢ WPm c Φ.
  Proof.
    iIntros (Hp [c0 Hc0]) "H". iApply mwp_lift_nomem; first by rewrite Hp.
    iSplit.
    { iIntros (m) "_ !%". rewrite /mstep Hp /=. split; [by eauto|]. by move=> ?? []. }
    iIntros "!>" (m c'). rewrite /mstep Hp /=. iIntros ([? _]) "$". by iApply "H".
  Qed.

  Lemma mwp_pure_det c P c0 Φ :
    plan σ c = Apure P -> P c0 -> (forall c', P c' -> c' = c0) ->
    ▷ WPm c0 Φ ⊢ WPm c Φ.
  Proof.
    iIntros (Hp H0 Hdet) "H". iApply mwp_pure; [done|by eauto|].
    iIntros "!>" (c' ->%Hdet). done.
  Qed.

  Lemma mwp_mem c P c0 Φ :
    plan σ c = Amem P ->
    (∀ m, ⎡mem_interp m⎤ -∗ [| P m c0 /\ forall c', P m c' -> c' = c0 |]) ∧
    ▷ WPm c0 Φ
    ⊢ WPm c Φ.
  Proof.
    iIntros (Hp) "H". iApply mwp_lift; first by rewrite Hp.
    iIntros (m) "Hm".
    iAssert ⌜P m c0 /\ forall c', P m c' -> c' = c0⌝%I as %[H0 Hdet].
    { iDestruct "H" as "[H _]". by iDestruct ("H" with "Hm") as %?. }
    iApply fupd_mask_intro; first set_solver. iIntros "Hclose".
    iSplit. { iPureIntro. exists c0, m. by rewrite /mstep Hp. }
    iDestruct "H" as "[_ H]". iIntros "!>" (c' m'). rewrite /mstep Hp /=.
    iIntros ([->%Hdet ->]). iMod "Hclose" as "_". iModIntro. iFrame.
  Qed.

  Lemma mwp_assume c φ c' Φ :
    plan σ c = Aassume φ c' -> φ -> ▷ WPm c' Φ ⊢ WPm c Φ.
  Proof.
    iIntros (Hp Hφ) "H". iApply mwp_lift_nomem; first by rewrite Hp.
    iSplit.
    { iIntros (m) "_ !%". rewrite /mstep Hp /=. split; [by eauto|].
      by move=> ?? [[_ []]|[_ []]]. }
    iIntros "!>" (m c1). rewrite /mstep Hp /=. iIntros ([[_ [-> _]]|[? _]]) "$"; done.
  Qed.

  Lemma mwp_loop c Φ : plan σ c = Aloop -> ⊢ WPm c Φ.
  Proof.
    iIntros (Hp). iLöb as "IH". iApply mwp_lift_nomem; first by rewrite Hp.
    iSplit.
    { iIntros (m) "_ !%". rewrite /mstep Hp /=. split; [by eauto|]. by move=> ?? []. }
    iIntros "!>" (m c1). rewrite /mstep Hp /=. iIntros ([-> _]) "$". done.
  Qed.

  (** If [φ] does not hold, the machine loops. This lemma uses the excluded
      middle. *)
  Lemma mwp_assume_em c φ c' Φ :
    plan σ c = Aassume φ c' -> ▷ ([| φ |] -∗ WPm c' Φ) ⊢ WPm c Φ.
  Proof.
    iIntros (Hp) "H". iLöb as "IH". iApply mwp_lift_nomem; first by rewrite Hp.
    iSplit.
    { iIntros (m) "_ !%". rewrite /mstep Hp /=. split.
      - destruct (Classical_Prop.classic φ); eauto 6.
      - by move=> ?? [[_ []]|[_ []]]. }
    iIntros "!>" (m c1). rewrite /mstep Hp /=. iIntros ([[? [-> _]]|[? [-> _]]]) "$".
    - by iApply "H".
    - by iApply "IH".
  Qed.

  (** The logic has the value [v] up to [val_related] ([tptsto_fuzzyR]). *)
  Lemma mwp_load c ty p k v Φ :
    plan σ c = Aload ty p k ->
    (∃ q v', [| val_related ty v v' |] ∗ p |-> tptstoR ty q v' ∗ True) ∧
    ▷ (∀ w, [| val_related ty v w |] -∗ WPm (k w) Φ)
    ⊢ WPm c Φ.
  Proof.
    iIntros (Hp) "H". iApply mwp_lift_nomem; first by rewrite Hp.
    iSplit.
    { iIntros (m) "Hm". iDestruct "H" as "[H _]".
      iDestruct "H" as (q v') "(_ & H & _)".
      iDestruct (mem_interp_load with "Hm H") as %[[w Hw] _]. iPureIntro.
      rewrite /mstep Hp /=. split; [by eauto 6|]. by move=> ?? [? [_ []]]. }
    iIntros "!>" (m c1). rewrite /mstep Hp /=.
    iIntros ([w [Hw [-> _]]]) "Hm".
    iAssert ⌜val_related ty v w⌝%I as %Hrel.
    { iDestruct "H" as "[H _]". iDestruct "H" as (q v') "(%Hv & H & _)".
      iDestruct (mem_interp_load with "Hm H") as %[_ Hrel]. iPureIntro.
      etrans; first done. exact: Hrel. }
    iDestruct "H" as "[_ H]". iFrame "Hm". by iApply "H".
  Qed.

  Lemma mwp_store c ty b p w c' v0 v Φ :
    plan σ c = Astore ty b p w c' ->
    val_related ty v w ->
    has_type v ty -∗
    p |-> tptstoR ty (cQp.mut 1) v0 -∗
    ▷ (p |-> tptstoR ty (cQp.mk b 1) v -∗ WPm c' Φ) -∗
    WPm c Φ.
  Proof.
    iIntros (Hp Hrel) "#T Hp H". iApply mwp_lift; first by rewrite Hp.
    iIntros (m) "Hm".
    iDestruct (mem_interp_store _ _ b _ _ w v Hrel with "Hm Hp T") as "[%Hred Hstore]".
    iApply fupd_mask_intro; first set_solver. iIntros "Hclose".
    iSplit. { iPureIntro. destruct Hred as [m' ?]. exists c', m'. by rewrite /mstep Hp. }
    iIntros "!>" (c1 m'). rewrite /mstep Hp /=. iIntros ([Hs ->]).
    iMod "Hclose" as "_". iMod ("Hstore" $! m' with "[//]") as "[$ Hp]".
    iModIntro. by iApply "H".
  Qed.

  Lemma mwp_retag c ty b b' p c' v Φ :
    plan σ c = Aretag ty b b' p c' ->
    p |-> tptstoR ty (cQp.mk b 1) v -∗
    ▷ (p |-> tptstoR ty (cQp.mk b' 1) v -∗ WPm c' Φ) -∗
    WPm c Φ.
  Proof.
    iIntros (Hp) "Hp H". iApply mwp_lift; first by rewrite Hp.
    iIntros (m) "Hm".
    iDestruct (mem_interp_retag _ _ b b' with "Hm Hp") as "[%Hred Hretag]".
    iApply fupd_mask_intro; first set_solver. iIntros "Hclose".
    iSplit. { iPureIntro. destruct Hred as [m' ?]. exists c', m'. by rewrite /mstep Hp. }
    iIntros "!>" (c1 m'). rewrite /mstep Hp /=. iIntros ([Hs ->]).
    iMod "Hclose" as "_". iMod ("Hretag" $! m' with "[//]") as "[$ Hp]".
    iModIntro. by iApply "H".
  Qed.

  Lemma mwp_alloc c ty k Φ :
    plan σ c = Aalloc ty k ->
    ▷ (∀ p : ptr, p |-> tptstoR ty (cQp.mut 1) Vundef -∗ WPm (k p) Φ) ⊢ WPm c Φ.
  Proof.
    iIntros (Hp) "H". iLöb as "IH". iApply mwp_lift; first by rewrite Hp.
    iIntros (m) "Hm". iApply fupd_mask_intro; first set_solver. iIntros "Hclose".
    iSplit. { iPureIntro. exists c, m. rewrite /mstep Hp /=. by right. }
    iIntros "!>" (c1 m'). rewrite /mstep Hp /=.
    iIntros ([[p [Ha ->]]|[-> ->]]); iMod "Hclose" as "_".
    - iMod (mem_interp_alloc with "Hm") as "[$ Hp]"; first done.
      iModIntro. by iApply "H".
    - iModIntro. iFrame "Hm". by iApply "IH".
  Qed.

  Lemma mwp_free c ty p c' b v Φ :
    plan σ c = Afree ty p c' ->
    p |-> tptstoR ty (cQp.mk b 1) v -∗ ▷ WPm c' Φ -∗ WPm c Φ.
  Proof.
    iIntros (Hp) "Hp H". iApply mwp_lift; first by rewrite Hp.
    iIntros (m) "Hm".
    iDestruct (mem_interp_free with "Hm Hp") as "[%Hred Hfree]".
    iApply fupd_mask_intro; first set_solver. iIntros "Hclose".
    iSplit. { iPureIntro. destruct Hred as [m' ?]. exists c', m'. by rewrite /mstep Hp. }
    iIntros "!>" (c1 m'). rewrite /mstep Hp /=. iIntros ([Hs ->]).
    iMod "Hclose" as "_". iMod ("Hfree" $! m' with "[//]") as "$".
    iModIntro. done.
  Qed.

  (** ** The weakest preconditions *)

  (**
  Each definition has these parts:

  - It quantifies over the translation units [tu'] that extend [tu], and the
    machine runs in [tu']. Thus, the frame rules for [sub_module] hold.
  - It has [denoteModule tu'] as a premise. Thus, the rules [wp_*_models]
    hold.
  - The stack [K] must accept the results that the postcondition [Q] permits.
    The stack can use the typing of the result. Thus, the rules
    [wp_*_well_typed] hold.
  - For an operand, the stack must accept each machine value that represents
    the value of the logic ([val_related]).
  *)

  Definition wp_operand_m (tu : translation_unit) (ρ : region) (e : Expr)
      (Q : val -> FreeTemps -> epred) : mpred :=
    ∀ tu', [| sub_module tu tu' |] -∗ denoteModule tu' -∗ ∀ K Φ,
      (∀ v free, has_type v (type_of e) -∗ Q v free -∗
         ∀ w, [| val_related (type_of e) v w |] -∗ WPm (Fret (Rval w free), K) Φ) -∗
      WPm (Feval VCo tu' ρ e, K) Φ.

  Definition wp_glval_m (vc : vcat) (tu : translation_unit) (ρ : region) (e : Expr)
      (Q : ptr -> FreeTemps -> epred) : mpred :=
    ∀ tu', [| sub_module tu tu' |] -∗ denoteModule tu' -∗ ∀ K Φ,
      (∀ p free, reference_to (type_of e) p -∗ Q p free -∗
         WPm (Fret (Rloc p free), K) Φ) -∗
      WPm (Feval vc tu' ρ e, K) Φ.

  Definition wp_lval_m := wp_glval_m VCl.
  Definition wp_xval_m := wp_glval_m VCx.

  (** A glvalue that can be a bit-field gives the result [Rbf]. There is
      no typing fact ([wp_bitfield_glval] has no [well_typed] rule): the
      frames that use the result check the bit-field. *)
  Definition wp_bitfield_glval_m (tu : translation_unit) (ρ : region) (e : Expr)
      (Q : ptr * option bf_designator -> FreeTemps -> epred) : mpred :=
    ∀ tu', [| sub_module tu tu' |] -∗ denoteModule tu' -∗ ∀ K Φ,
      (∀ p od free, Q (p, od) free -∗ WPm (Fret (Rbf p od free), K) Φ) -∗
      WPm (Fbf tu' ρ e, K) Φ.

  (** The quantification over the types [ty'] gives [wp_init_type_equiv]. *)
  Definition wp_init_m (tu : translation_unit) (ρ : region) (ty : exprtype)
      (p : ptr) (e : Expr) (Q : FreeTemps -> epred) : mpred :=
    ∀ tu', [| sub_module tu tu' |] -∗ denoteModule tu' -∗
    ∀ ty' : type, [| equiv (A:=type) ty ty' |] -∗ ∀ K Φ,
      (∀ free, (∀ ty'' : type, [| equiv (A:=type) ty ty'' |] -∗ reference_to ty'' p) -∗ Q free -∗
         WPm (Fret (Rtemps free), K) Φ) -∗
      WPm (Finit tu' ρ ty' p e, K) Φ.

  (** The outcome [rt] is not a <<goto>> to a label that is not in [ls]. *)
  Definition goto_in (ls : list ident) (rt : ReturnType) : Prop :=
    if rt is Goto l then is_label l ls = true else True.

  (** The outcomes that a statement can have. This is precise for the
      statements that have a frame rule only for some outcomes
      ([wp_break_frame], [wp_continue_frame], [wp_return_frame] and
      [wp_return_nrvo_frame]) and for <<goto>> ([goto_exits]). The rules of
      <<goto>> use it: the logic lets a <<goto>> jump back only to the labels
      that [goto_exits] permits ([back_goto_targets], [case_goto_targets]). *)
  Definition may_exit (s : Stmt) (rt : ReturnType) : Prop :=
    match s with
    | Sbreak => rt = Break
    | Scontinue => rt = Continue
    | Sreturn None => rt = ReturnVoid
    | Sreturn (Some _) => exists p, rt = ReturnVal p
    | Sreturn_nrvo x _ => (exists p, rt = ReturnVal p) \/ (exists p, rt = ReturnNRVO x p)
    | _ => goto_in (goto_exits s) rt
    end.

  Lemma may_exit_goto s rt : may_exit s rt -> goto_in (goto_exits s) rt.
  Proof.
    destruct s as [| | | | | | | | | | | |[]|x| | | | | | |] => //=.
    all: by [move=> -> | move=> [? ->] | move=> [[? ->]|[? ->]]].
  Qed.

  Definition wp_m (tu : translation_unit) (ρ : region) (s : Stmt) (Q : Kpred) : mpred :=
    ∀ tu', [| sub_module tu tu' |] -∗ denoteModule tu' -∗ ∀ K Φ,
      (∀ rt, [| may_exit s rt |] -∗ Q rt -∗ WPm (Fret (Rstmt rt), K) Φ) -∗
      WPm (Fexec tu' ρ s, K) Φ.

  (** The update gives [fupd_spec]; the pure fact gives
      [wp_fptr_complete_type]. *)
  Definition wp_fptr_m (ft : type) (fp : ptr) (args : list ptr) (Q : ptr -> epred) : mpred :=
    |={⊤}=>
    ([| exists cc ar tret targs, ft = Tfunction (@FunctionType _ cc ar tret targs) |] ∧
     ∀ K Φ, (∀ r, Q r -∗ WPm (Fret (Robj r), K) Φ) -∗ WPm (Fcall ft fp args, K) Φ).

  (** The model of [wp_const] ([logic/const.v]). It does not depend on the
      translation unit: the machine supports the scalar types only. *)
  Definition wp_const_m (tu : translation_unit) (from to : cQp.t) (p : ptr)
      (ty : decltype) (Q : epred) : mpred :=
    ∀ K Φ, (Q -∗ WPm (Fret Rdone, K) Φ) -∗ WPm (Fconst from to p ty, K) Φ.

  (** The machine does not support the builtin functions: it loops where the
      rules of BRiCk use [wp_builtin]. Thus the trivial model is
      sufficient. *)
  Definition wp_builtin_m_def (b : BuiltinFn) (fty : functype) (args : list val)
      (Q : val -> epred) : mpred := True.
  (** The model is sealed. Thus [wp_builtin_m b fty args Q] and
      [wp_builtin_m b fty args Q'] are not convertible, as for the parameter
      [wp_builtin]. *)
  Definition wp_builtin_m_aux : seal (@wp_builtin_m_def). Proof. by eexists. Qed.
  Definition wp_builtin_m := wp_builtin_m_aux.(unseal).
  Definition wp_builtin_m_eq : @wp_builtin_m = @wp_builtin_m_def :=
    wp_builtin_m_aux.(seal_eq).

  (** The model of [wp_atom]: the operation that [atom_decode] gives is one
      machine step ([Aatom], [Fatom]). The fancy updates before and after
      the step have the mask [M], thus a rule can open invariants (in [M])
      around the step ([wrap_shift], [AU1]): this is the physical atomicity
      that Iris needs. The result has the type [atom_ret_type ao ty]. The
      machine loops on the operations that [atom_decode] does not support;
      for them the model is [True]. *)
  Definition wp_atom_m (M : coPset) (ao : AtomicOp) (ty : type) (args : list val)
      (Q : val -> mpred) : mpred :=
    match atom_decode ao ty args with
    | Some op =>
        ∀ m, ⎡mem_interp m⎤ ={M,∅}=∗
          [| exists m' w, atom_step σ m ty op m' w |] ∗
          ▷ ∀ m' w, [| atom_step σ m ty op m' w |] ={∅,M}=∗
            ⎡mem_interp m'⎤ ∗ has_type w (atom_ret_type ao ty) ∗ Q w
    | None => True
    end.

  (** ** The structural rules *)

  (** *** [wp_operand] *)

  Lemma wp_operand_m_shift tu ρ e Q :
    (|={⊤}=> wp_operand_m tu ρ e (fun v free => |={⊤}=> Q v free)) ⊢ wp_operand_m tu ρ e Q.
  Proof.
    iIntros "H" (tu' Hsub) "#M". iIntros (K Φ) "HK". iApply mwp_fupd. iMod "H".
    iModIntro. iApply ("H" $! tu' with "[//] M"). iIntros (v free) "T >Q".
    iApply ("HK" with "T Q").
  Qed.

  Lemma wp_operand_m_models tu ρ e Q :
    (denoteModule tu -∗ wp_operand_m tu ρ e Q) ⊢ wp_operand_m tu ρ e Q.
  Proof.
    iIntros "H" (tu' Hsub) "#M". iApply ("H" with "[] [//] M").
    by iApply (denoteModule_weaken with "M").
  Qed.

  Lemma wp_operand_m_frame tu1 tu2 ρ e Q1 Q2 :
    sub_module tu1 tu2 ->
    (∀ v free, Q1 v free -∗ Q2 v free) ⊢ wp_operand_m tu1 ρ e Q1 -∗ wp_operand_m tu2 ρ e Q2.
  Proof.
    iIntros (Hsub) "HQ H". iIntros (tu' Hsub') "#M". iIntros (K Φ) "HK".
    iApply ("H" $! tu' with "[%] M"); first by etrans.
    iIntros (v free) "T Q". iApply ("HK" with "T"). by iApply "HQ".
  Qed.

  #[global] Instance wp_operand_m_ne n :
    Proper (eq ==> eq ==> eq ==> pointwise_relation _ (pointwise_relation _ (dist n)) ==> dist n)
      wp_operand_m.
  Proof. intros ?? -> ?? -> ?? -> Q1 Q2 HQ. rewrite /wp_operand_m. solve_proper. Qed.

  Lemma wp_operand_m_well_typed tu ρ e Q :
    wp_operand_m tu ρ e (fun v free => has_type v (type_of e) -∗ Q v free)
    ⊢ wp_operand_m tu ρ e Q.
  Proof.
    iIntros "H" (tu' Hsub) "#M". iIntros (K Φ) "HK".
    iApply ("H" $! tu' with "[//] M"). iIntros (v free) "#T Q".
    iApply ("HK" with "T"). by iApply "Q".
  Qed.

  (** *** [wp_lval] and [wp_xval] *)

  Lemma wp_glval_m_shift vc tu ρ e Q :
    (|={⊤}=> wp_glval_m vc tu ρ e (fun v free => |={⊤}=> Q v free)) ⊢ wp_glval_m vc tu ρ e Q.
  Proof.
    iIntros "H" (tu' Hsub) "#M". iIntros (K Φ) "HK". iApply mwp_fupd. iMod "H".
    iModIntro. iApply ("H" $! tu' with "[//] M"). iIntros (v free) "T >Q".
    iApply ("HK" with "T Q").
  Qed.

  Lemma wp_glval_m_models vc tu ρ e Q :
    (denoteModule tu -∗ wp_glval_m vc tu ρ e Q) ⊢ wp_glval_m vc tu ρ e Q.
  Proof.
    iIntros "H" (tu' Hsub) "#M". iApply ("H" with "[] [//] M").
    by iApply (denoteModule_weaken with "M").
  Qed.

  Lemma wp_glval_m_frame vc tu1 tu2 ρ e Q1 Q2 :
    sub_module tu1 tu2 ->
    (∀ v free, Q1 v free -∗ Q2 v free)
    ⊢ wp_glval_m vc tu1 ρ e Q1 -∗ wp_glval_m vc tu2 ρ e Q2.
  Proof.
    iIntros (Hsub) "HQ H". iIntros (tu' Hsub') "#M". iIntros (K Φ) "HK".
    iApply ("H" $! tu' with "[%] M"); first by etrans.
    iIntros (v free) "T Q". iApply ("HK" with "T"). by iApply "HQ".
  Qed.

  Lemma wp_glval_m_well_typed vc tu ρ e Q :
    wp_glval_m vc tu ρ e (fun p free => reference_to (type_of e) p -∗ Q p free)
    ⊢ wp_glval_m vc tu ρ e Q.
  Proof.
    iIntros "H" (tu' Hsub) "#M". iIntros (K Φ) "HK".
    iApply ("H" $! tu' with "[//] M"). iIntros (v free) "#T Q".
    iApply ("HK" with "T"). by iApply "Q".
  Qed.

  #[global] Instance wp_glval_m_ne vc n :
    Proper (eq ==> eq ==> eq ==> pointwise_relation _ (pointwise_relation _ (dist n)) ==> dist n)
      (wp_glval_m vc).
  Proof. intros ?? -> ?? -> ?? -> Q1 Q2 HQ. rewrite /wp_glval_m. solve_proper. Qed.

  (** *** [wp_bitfield_glval] *)

  Lemma wp_bitfield_glval_m_shift tu ρ e Q :
    (|={⊤}=> wp_bitfield_glval_m tu ρ e (fun r free => |={⊤}=> Q r free))
    ⊢ wp_bitfield_glval_m tu ρ e Q.
  Proof.
    iIntros "H" (tu' Hsub) "#M". iIntros (K Φ) "HK". iApply mwp_fupd. iMod "H".
    iModIntro. iApply ("H" $! tu' with "[//] M"). iIntros (p od free) ">Q".
    iApply ("HK" with "Q").
  Qed.

  Lemma wp_bitfield_glval_m_models tu ρ e Q :
    (denoteModule tu -∗ wp_bitfield_glval_m tu ρ e Q) ⊢ wp_bitfield_glval_m tu ρ e Q.
  Proof.
    iIntros "H" (tu' Hsub) "#M". iApply ("H" with "[] [//] M").
    by iApply (denoteModule_weaken with "M").
  Qed.

  Lemma wp_bitfield_glval_m_frame tu1 tu2 ρ e Q1 Q2 :
    sub_module tu1 tu2 ->
    (∀ r free, Q1 r free -∗ Q2 r free)
    ⊢ wp_bitfield_glval_m tu1 ρ e Q1 -∗ wp_bitfield_glval_m tu2 ρ e Q2.
  Proof.
    iIntros (Hsub) "HQ H". iIntros (tu' Hsub') "#M". iIntros (K Φ) "HK".
    iApply ("H" $! tu' with "[%] M"); first by etrans.
    iIntros (p od free) "Q". iApply "HK". by iApply "HQ".
  Qed.

  #[global] Instance wp_bitfield_glval_m_ne n :
    Proper (eq ==> eq ==> eq ==> pointwise_relation _ (pointwise_relation _ (dist n)) ==> dist n)
      wp_bitfield_glval_m.
  Proof. intros ?? -> ?? -> ?? -> Q1 Q2 HQ. rewrite /wp_bitfield_glval_m. solve_proper. Qed.

  (** *** [wp_init] *)

  Lemma wp_init_m_shift tu ρ ty p e Q :
    (|={⊤}=> wp_init_m tu ρ ty p e (fun free => |={⊤}=> Q free)) ⊢ wp_init_m tu ρ ty p e Q.
  Proof.
    iIntros "H" (tu' Hsub) "#M". iIntros (ty' Hty K Φ) "HK". iApply mwp_fupd. iMod "H".
    iModIntro. iApply ("H" $! tu' with "[//] M [//]"). iIntros (free) "T >Q".
    iApply ("HK" with "T Q").
  Qed.

  Lemma wp_init_m_models tu ρ ty p e Q :
    (denoteModule tu -∗ wp_init_m tu ρ ty p e Q) ⊢ wp_init_m tu ρ ty p e Q.
  Proof.
    iIntros "H" (tu' Hsub) "#M". iApply ("H" with "[] [//] M").
    by iApply (denoteModule_weaken with "M").
  Qed.

  Lemma wp_init_m_frame tu1 tu2 ρ ty p e Q1 Q2 :
    sub_module tu1 tu2 ->
    (∀ free, Q1 free -∗ Q2 free)
    ⊢ wp_init_m tu1 ρ ty p e Q1 -∗ wp_init_m tu2 ρ ty p e Q2.
  Proof.
    iIntros (Hsub) "HQ H". iIntros (tu' Hsub') "#M". iIntros (ty' Hty K Φ) "HK".
    iApply ("H" $! tu' with "[%] M [//]"); first by etrans.
    iIntros (free) "T Q". iApply ("HK" with "T"). by iApply "HQ".
  Qed.

  Lemma wp_init_m_well_typed tu ρ ty p e Q :
    wp_init_m tu ρ ty p e (fun free => reference_to ty p -∗ Q free)
    ⊢ wp_init_m tu ρ ty p e Q.
  Proof.
    iIntros "H" (tu' Hsub) "#M". iIntros (ty' Hty K Φ) "HK".
    iApply ("H" $! tu' with "[//] M [//]"). iIntros (free) "#T Q".
    iApply ("HK" with "T"). iApply "Q". by iApply "T".
  Qed.

  Lemma wp_init_m_type_equiv tu ρ ty1 ty2 p e Q :
    ty1 ≡ ty2 -> wp_init_m tu ρ ty1 p e Q ⊣⊢ wp_init_m tu ρ ty2 p e Q.
  Proof.
    have Hgen : forall ty1 ty2, ty1 ≡ ty2 ->
      wp_init_m tu ρ ty1 p e Q ⊢ wp_init_m tu ρ ty2 p e Q.
    { clear. move=> ty1 ty2 Hty.
      iIntros "H" (tu' Hsub) "#M". iIntros (ty' Hty' K Φ) "HK".
      iApply ("H" $! tu' with "[//] M [%]"); first by etrans.
      iIntros (free) "T Q". iApply ("HK" with "[T] Q").
      iIntros (ty'' Hty''). iApply "T". iPureIntro. by etrans. }
    move=> Hty. iSplit; iApply Hgen; done.
  Qed.

  #[global] Instance wp_init_m_ne n :
    Proper (eq ==> eq ==> equiv ==> eq ==> eq ==> pointwise_relation _ (dist n) ==> dist n)
      wp_init_m.
  Proof.
    intros ?? -> ?? -> t1 t2 Ht ?? -> ?? -> Q1 Q2 HQ.
    etrans; first (apply equiv_dist; exact: wp_init_m_type_equiv).
    rewrite /wp_init_m. solve_proper.
  Qed.

  (** *** [wp] *)

  Lemma wp_m_shift tu ρ s (Q : Kpred) :
    (|={⊤}=> wp_m tu ρ s (|={⊤}=> Q)) ⊢ wp_m tu ρ s Q.
  Proof.
    iIntros "H" (tu' Hsub) "#M". iIntros (K Φ) "HK". iApply mwp_fupd. iMod "H".
    iModIntro. iApply ("H" $! tu' with "[//] M"). iIntros (rt Hrt) "Q".
    iApply mwp_fupd. rewrite monPred_at_fupd. iMod "Q". iModIntro.
    iApply ("HK" with "[//] Q").
  Qed.

  Lemma wp_m_models tu ρ s Q :
    (denoteModule tu -∗ wp_m tu ρ s Q) ⊢ wp_m tu ρ s Q.
  Proof.
    iIntros "H" (tu' Hsub) "#M". iApply ("H" with "[] [//] M").
    by iApply (denoteModule_weaken with "M").
  Qed.

  (** The frame rule that the partial frame rules of [stmt.v] need. *)
  Lemma wp_m_frame_may_exit tu1 tu2 ρ s (Q1 Q2 : Kpred) :
    sub_module tu1 tu2 ->
    (∀ rt, [| may_exit s rt |] -∗ Q1 rt -∗ Q2 rt) ⊢ wp_m tu1 ρ s Q1 -∗ wp_m tu2 ρ s Q2.
  Proof.
    iIntros (Hsub) "HQ H". iIntros (tu' Hsub') "#M". iIntros (K Φ) "HK".
    iApply ("H" $! tu' with "[%] M"); first by etrans.
    iIntros (rt Hrt) "Q". iApply ("HK" with "[//]"). by iApply "HQ".
  Qed.

  Lemma wp_m_frame tu1 tu2 ρ s (Q1 Q2 : Kpred) :
    sub_module tu1 tu2 ->
    (∀ rt, Q1 rt -∗ Q2 rt) ⊢ wp_m tu1 ρ s Q1 -∗ wp_m tu2 ρ s Q2.
  Proof.
    iIntros (Hsub) "HQ". iApply wp_m_frame_may_exit; first done.
    iIntros (rt _). iApply "HQ".
  Qed.

  #[global] Instance wp_m_ne n :
    Proper (eq ==> eq ==> eq ==> dist n ==> dist n) wp_m.
  Proof. rewrite /wp_m. solve_proper. Qed.

  (** *** [wp_fptr] *)

  #[global] Instance wp_fptr_m_ne ft fp args n :
    Proper (pointwise_relation _ (dist n) ==> dist n) (wp_fptr_m ft fp args).
  Proof. rewrite /wp_fptr_m. solve_proper. Qed.

  Lemma wp_fptr_m_complete_type ft fp args Q :
    wp_fptr_m ft fp args Q
    ⊢ |={⊤}=> (wp_fptr_m ft fp args Q ∗
        [| exists cc ar tret targs, ft = Tfunction (@FunctionType _ cc ar tret targs) |]).
  Proof.
    iIntros ">H". iDestruct "H" as "[%Hft H]". iModIntro.
    iSplitL; last done. iModIntro. iSplit; first done. iExact "H".
  Qed.

  Lemma wp_fptr_m_frame_fupd ft fp args Q1 Q2 :
    (∀ v, Q1 v -∗ |={⊤}=> Q2 v) ⊢ wp_fptr_m ft fp args Q1 -∗ wp_fptr_m ft fp args Q2.
  Proof.
    iIntros "HQ >H". iDestruct "H" as "[%Hft H]". iModIntro.
    iSplit; first done. iIntros (K Φ) "HK". iApply "H".
    iIntros (r) "Q". iMod ("HQ" with "Q") as "Q". by iApply "HK".
  Qed.

  Lemma wp_fptr_m_fupd ft fp args Q :
    wp_fptr_m ft fp args (fun v => |={⊤}=> Q v) ⊢ wp_fptr_m ft fp args Q.
  Proof. iApply wp_fptr_m_frame_fupd. by iIntros (v) "H". Qed.

  Lemma wp_fptr_m_fupd_spec ft fp args Q :
    (|={⊤}=> wp_fptr_m ft fp args Q) ⊢ wp_fptr_m ft fp args Q.
  Proof. by iIntros ">H". Qed.

  (** The use of [wp_fptr_m] on a stack. *)
  Lemma wp_fptr_m_elim ft fp args Q K Φ :
    wp_fptr_m ft fp args Q -∗
    (∀ r, Q r -∗ WPm (Fret (Robj r), K) Φ) -∗ WPm (Fcall ft fp args, K) Φ.
  Proof. iIntros ">[_ H] HK". by iApply "H". Qed.

  (** *** [wp_builtin] *)

  Lemma wp_builtin_m_intro P b fty args Q : P ⊢ wp_builtin_m b fty args Q.
  Proof. rewrite wp_builtin_m_eq. by iIntros. Qed.

  Lemma wp_builtin_m_frame b fty args Q Q' :
    (∀ v, Q v -∗ Q' v) ⊢ wp_builtin_m b fty args Q -∗ wp_builtin_m b fty args Q'.
  Proof. rewrite wp_builtin_m_eq. by iIntros. Qed.

  Lemma wp_builtin_m_shift b fty args Q :
    (|={⊤}=> wp_builtin_m b fty args (fun v => |={⊤}=> Q v)) ⊢ wp_builtin_m b fty args Q.
  Proof. apply wp_builtin_m_intro. Qed.
End with_cpp.
