(*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)

(** * Soundness of the rules for atomic operations

Each lemma of this file has the statement of an axiom of [logic/atomics.v].
The model of [wp_atom] ([wp_atom_m]) is one machine step ([Aatom]) between
two fancy updates with the mask [M] of the rule. The machine evaluates the
arguments of [Eatomic] in the order [nd] ([Fatom_args]), then does the
operation ([Fatom]).

The machine supports the loads, the stores, the exchanges of a value
([__atomic_exchange_n]) and the fetch-and-op operations, on access types
whose values have one representation ([nonraw_type]). The machine loops on
the compare-exchange operations and on the generic exchange: for them
[wp_atom_m] is [True], thus their rules hold. *)

Require Import iris.program_logic.weakestpre.
Require Import skylabs.iris.extra.proofmode.proofmode.
Require Import skylabs.iris.extra.bi.errors.

Require Import skylabs.lang.cpp.logic.
Require Import skylabs.lang.cpp.logic.atomics.
Require Import skylabs.lang.cpp.model.opsem.sound_base.
Require Import skylabs.lang.cpp.model.opsem.expr_binop_sound.

Module Type atomic_sound_F (Import Mem : OPSEM_MEM) (Import Env : OPSEM_ENV Mem)
    (Import expr_binop_sound : expr_binop_sound_F Mem Env).
Import Env.WPE Env.const Env.builtins Env.cptr Env.destroy Env.initializers Env.call Env.func Env.atomics Env.E Env.S Env.E__newdelete Env.E__bitfield.

(** The weakest precondition of the atomic builtins ([wp_atom] of
    [logic/atomics.v]) is the definition of [wp_model.v].

    TODO(discrepancy): [OpsemEnv] has no instance of this class. The
    parameter [wp_atom] of BRiCk does not take the [cpp_logic] instance:
    its type is [forall thread_info Σ, genv -> coPset -> ...], because its
    declaration is in a section and its type does not mention the
    instance. The model [wp_atom_m] uses the instance ([mem_interp],
    [has_type]). Thus no definition of [wp_atom] is equal to the model for
    each instance. The smallest fix to BRiCk: declare [wp_atom] with the
    binder [`{Σ : cpp_logic}]. Then this equation is a field of [WpModel]
    ([opsem_env.v]). The soundness lemmas of this file take this class as a
    hypothesis. *)
Class WpAtomModel `{!cpp_logic thread_info Σ} {σ : genv} : Prop :=
{ wp_atom_unseal : wp_atom (resolve:=σ) = wp_atom_m }.

#[local] Set Printing Coercions.

(** For the types of [nonraw_type], [val_related] is the equality. *)
Lemma val_related_nonraw {σ : genv} t v w : nonraw_type t -> val_related t v w -> v = w.
Proof.
  move=> Ht H. move: Ht. induction H => //= Ht; auto.
  all: by move: Ht => /bool_decide_unpack.
Qed.

(** The results of [atomic_eval] are values of the type. *)
Lemma atom_eval_bound info sz sgn f n1 n2 :
  bitsize.bound (int_rank.bitsize info sz) sgn (atom_eval info sz sgn f n1 n2).
Proof.
  rewrite /atom_eval. destruct sgn; first exact: to_signed_bounded.
  rewrite /bitsize.bound /bitsize.min_val /bitsize.max_val /trim.
  destruct (int_rank.bitsize info sz); rewrite /=;
    try generalize (Z_mod_lt (f n1 n2) (2 ^ 8) ltac:(lia));
    try generalize (Z_mod_lt (f n1 n2) (2 ^ 16) ltac:(lia));
    try generalize (Z_mod_lt (f n1 n2) (2 ^ 32) ltac:(lia));
    try generalize (Z_mod_lt (f n1 n2) (2 ^ 64) ltac:(lia));
    try generalize (Z_mod_lt (f n1 n2) (2 ^ 128) ltac:(lia)); lia.
Qed.

Section with_cpp.
  Context {thread_info : biIndex} {Σ : gFunctors} {CL : cpp_logic thread_info Σ}.
  Context {σ : genv}.
  (** The model does not give this hypothesis (see [WpAtomModel]). *)
  Context {WA : WpAtomModel}.
  #[local] Set Default Proof Using "WA".


  (** The statement of the axiom [ax] of BRiCk. *)
  #[local] Notation RULE ax :=
    ltac:(let T := type of (ax thread_info Σ CL σ) in exact T) (only parsing).

  (** ** The lifting lemma of the atomic step *)

  Lemma mwp_atom c ty op k Φ :
    plan σ c = Aatom ty op k ->
    (∀ m, ⎡mem_interp m⎤ ={⊤,∅}=∗
       [| exists m' w, atom_step σ m ty op m' w |] ∗
       ▷ ∀ m' w, [| atom_step σ m ty op m' w |] ={∅,⊤}=∗ ⎡mem_interp m'⎤ ∗ WPm (k w) Φ)
    ⊢ WPm c Φ.
  Proof.
    iIntros (Hp) "H". iApply mwp_lift; first by rewrite Hp.
    iIntros (m) "Hm". iMod ("H" with "Hm") as "[%Hred H]". iModIntro.
    iSplit. { iPureIntro. destruct Hred as (m' & w & Hs). exists (k w), m'. rewrite /mstep Hp /=. eauto. }
    iIntros "!>" (c' m'). rewrite /mstep Hp /=. iIntros ([w [Hs ->]]).
    by iApply "H".
  Qed.

  (** The mask changes of [wrap_shift] around the step. *)
  Lemma wp_atom_wrap M ao ty args op (F : (val -> mpred) -> mpred) Q :
    atom_decode ao ty args = Some op ->
    (∀ (Q' : val -> mpred) m,
       ▷ F Q' ∗ ⎡mem_interp m⎤ ⊢ |={∅}=>
         [| exists m' w, atom_step σ m ty op m' w |] ∗
         ▷ ∀ m' w, [| atom_step σ m ty op m' w |] ={∅}=∗
           ⎡mem_interp m'⎤ ∗ has_type w (atom_ret_type ao ty) ∗ Q' w) ->
    wrap_shift M F Q ⊢ wp_atom_m M ao ty args Q.
  Proof.
    move=> Hd Hstep. rewrite /wp_atom_m Hd /wrap_shift.
    iIntros "[%mid H]" (m) "Hm". iMod "H".
    iMod (fupd_mask_subseteq ∅) as "Hclose"; first set_solver.
    iMod (Hstep with "[$H $Hm]") as "[$ H]". iIntros "!> !>" (m' w Hs).
    iMod ("H" with "[//]") as "($ & $ & Q)". iMod "Hclose" as "_". done.
  Qed.

  (** A points-to predicate with a value that is not raw is [primR]. *)
  Lemma tptsto_primR (pp : ptr) ty q v :
    ~~ is_raw v -> has_type v ty -∗ pp |-> tptstoR ty q v -∗ pp |-> primR ty q v.
  Proof.
    iIntros (Hr) "#T H". rewrite _at_primR. iFrame "T". iSplit; first done.
    rewrite -tptsto_fuzzyR_intro. done.
  Qed.

  (** ** The operations *)

  (** A load of a [primR] of a type of [nonraw_type]. *)
  Lemma load_step ty (pp : ptr) q v (m : mem) :
    nonraw_type ty ->
    pp |-> primR ty q v ∗ ⎡mem_interp m⎤ ⊢
      [| exists w, mem_load σ m ty pp w |] ∗ [| forall w, mem_load σ m ty pp w -> w = v |] ∗
      pp |-> tptstoR ty q v ∗ (pp |-> tptstoR ty q v -∗ pp |-> primR ty q v) ∗ ⎡mem_interp m⎤.
  Proof.
    iIntros (Hnr) "[Hp Hm]".
    iDestruct (primR_tptstoR_acc with "Hp") as (v') "(%Hv & Hpt & Hback)".
    have <- := val_related_nonraw _ _ _ Hnr Hv.
    iDestruct (mem_interp_load with "Hm Hpt") as %[Hex Hrel].
    iFrame "Hm Hpt". iSplit; first done. iSplit.
    - iPureIntro. move=> w /Hrel /(val_related_nonraw _ _ _ Hnr). done.
    - iIntros "Hpt". by iApply ("Hback" with "[%] Hpt").
  Qed.

  Lemma decode_load ty pp v2 :
    atom_decode "__atomic_load_n" ty [Vptr pp; v2] =
    if nonraw_type ty then Some (AOload pp) else None.
  Proof. rewrite /atom_decode. by case: (nonraw_type ty). Qed.

  Lemma wp_atom_load_cst : RULE (@atomics.wp_atom_load_cst).
  Proof.
    intros M memorder acc p Q. rewrite wp_atom_unseal. iIntros "[_ H]".
    destruct (atom_decode "__atomic_load_n" acc [p; memorder]) as [op|] eqn:Hd;
      last by rewrite /wp_atom_m Hd.
    destruct p; try by rewrite /atom_decode in Hd; case: (nonraw_type acc) Hd.
    rewrite decode_load in Hd. destruct (nonraw_type acc) eqn:Hnr => //. injection Hd as Hop. subst op.
    iApply (wp_atom_wrap with "H"); first by rewrite decode_load Hnr.
    iIntros (Q' m) "[H Hm]". iDestruct "H" as (v q) "[>Hp HQ]".
    iDestruct (observe (has_type v acc) with "Hp") as "#T".
    iDestruct (load_step with "[$Hp $Hm]") as "(%Hex & %Hdet & Hpt & Hback & Hm)"; first by rewrite Hnr.
    iModIntro. iSplit. { iPureIntro. destruct Hex as [w Hw]. by exists m, w. }
    iIntros "!>" (m' w [Hw ->]). rewrite (Hdet _ Hw). iFrame "Hm T".
    by iApply ("HQ" with "(Hback Hpt)").
  Qed.

  (** A store to [anyR] of a type of [atom_store_type]. *)
  Lemma wp_atom_store_cst : RULE (@atomics.wp_atom_store_cst).
  Proof.
    intros M memorder acc p Q v. rewrite wp_atom_unseal. iIntros "(_ & %Hv & H)".
    destruct (atom_decode "__atomic_store_n" acc [p; memorder; v]) as [op|] eqn:Hd;
      last by rewrite /wp_atom_m Hd.
    have [pp [Hp [Hnr [Hst [Hraw Hop]]]]] : exists pp, p = Vptr pp /\ nonraw_type acc /\
        atom_store_type acc /\ ~~ is_raw v /\ op = AOstore pp v.
    { move: Hd. rewrite /atom_decode. case: (nonraw_type acc) => //.
      destruct p => //. rewrite /ao_is bool_decide_true //.
      case Hs: (atom_store_type acc && negb (is_raw v)) => // -[<-].
      move: Hs => /andb_true_iff [-> /negb_true_iff ->]. by eexists; repeat split. }
    subst p op.
    move: (Hst); rewrite /atom_store_type => /Is_true_true /andb_true_iff [/andb_true_iff [/bool_decide_eq_true Herase Hnp] Hsc].
    destruct (scalar_type acc) as [[ty' c]|] eqn:Hs => //.
    have Hs' : scalar_type (erase_qualifiers acc) = Some (ty', c) by rewrite Herase.
    iApply (wp_atom_wrap with "H"); first done.
    iIntros (Q' m) "[H Hm]". iDestruct "H" as "[>Ha HQ]".
    iDestruct (_at_anyR_scalar with "[Ha]") as (v0) "Ha"; [exact: Hs'|by rewrite Herase|].
    rewrite Herase.
    iAssert (has_type v acc) as "#T".
    { iApply has_type_prop_has_type_noptr; [by rewrite Hnp|done]. }
    iDestruct (mem_interp_store _ _ false _ _ v v with "Hm Ha T") as "[%Hex Hstore]"; first done.
    iModIntro. iSplit. { iPureIntro. destruct Hex as [m' Hm']. by exists m', Vundef. }
    iIntros "!>" (m' w [Hm' ->]). iMod ("Hstore" with "[//]") as "[$ Hpt]".
    iModIntro. iSplit.
    - rewrite /atom_ret_type /ao_is bool_decide_true // has_type_void. by iPureIntro.
    - iApply "HQ". by iApply (tptsto_primR with "T Hpt").
  Qed.

  Lemma wp_atom_exchange_n_cst : RULE (@atomics.wp_atom_exchange_n_cst).
  Proof.
    intros M memorder acc p Q v. rewrite wp_atom_unseal. iIntros "(_ & %Hv & H)".
    destruct (atom_decode "__atomic_exchange_n" acc [p; memorder; v]) as [op|] eqn:Hd;
      last by rewrite /wp_atom_m Hd.
    have [pp [Hp [Hnr [Hnp [Hraw Hop]]]]] : exists pp, p = Vptr pp /\ nonraw_type acc /\
        nonptr_prim_type acc /\ ~~ is_raw v /\ op = AOxchg pp v.
    { move: Hd. rewrite /atom_decode. case: (nonraw_type acc) => //.
      destruct p => //. rewrite {1}/ao_is bool_decide_false //.
      rewrite /ao_is bool_decide_true //.
      case Hs: (nonptr_prim_type acc && negb (is_raw v)) => // -[<-].
      move: Hs => /andb_true_iff [-> /negb_true_iff ->]. by eexists; repeat split. }
    subst p op. iApply (wp_atom_wrap with "H"); first done.
    iIntros (Q' m) "[H Hm]". iDestruct "H" as (w0) "[>Hp HQ]".
    iDestruct (observe (has_type w0 acc) with "Hp") as "#T0".
    iDestruct (load_step with "[$Hp $Hm]") as "(%Hex & %Hdet & Hpt & _ & Hm)"; first done.
    iAssert (has_type v acc) as "#T".
    { iApply has_type_prop_has_type_noptr; [done|done]. }
    iDestruct (mem_interp_store _ _ false _ _ v v with "Hm Hpt T") as "[%Hex' Hstore]"; first done.
    iModIntro. iSplit.
    { iPureIntro. destruct Hex as [w Hw]. destruct Hex' as [m' Hm']. by exists m', w. }
    iIntros "!>" (m' w [Hw Hm']). rewrite (Hdet _ Hw).
    iMod ("Hstore" with "[//]") as "[$ Hpt]".
    iModIntro. iSplit.
    - rewrite /atom_ret_type /ao_is bool_decide_false //.
    - iApply "HQ". by iApply (tptsto_primR with "T Hpt").
  Qed.

  (** The fetch-and-op operations and the op-and-fetch operations. *)
  Lemma fetch_sound M ao post f p arg memorder (Q : val -> mpred) sz sgn :
    atom_fetch_fn ao = Some (post, f) ->
    ao_is ao "__atomic_store_n" = false -> ao_is ao "__atomic_exchange_n" = false ->
    [| has_type_prop (Vint arg) (Tnum sz sgn) |] **
    wrap_shift M (fun Q =>
      Exists n, _eqv p |-> primR (Tnum sz sgn) 1$m (Vint n) **
        (_eqv p |-> primR (Tnum sz sgn) 1$m (Vint (atom_eval (genv_abi σ) sz sgn f n arg)) -*
         Q (Vint (if post then atom_eval (genv_abi σ) sz sgn f n arg else n)))) Q
    ⊢ wp_atom_m M ao (Tnum sz sgn) [p; memorder; Vint arg] Q.
  Proof.
    move=> Hf Hst Hxc. iIntros "[_ H]".
    destruct (atom_decode ao (Tnum sz sgn) [p; memorder; Vint arg]) as [op|] eqn:Hd;
      last by rewrite /wp_atom_m Hd.
    have [pp [Hp [Hnr Hop]]] : exists pp, p = Vptr pp /\ nonraw_type (Tnum sz sgn) /\
        op = AOfetch post sz sgn f pp arg.
    { move: Hd. rewrite /atom_decode. case: (nonraw_type _) => //.
      destruct p => //. rewrite Hst Hxc Hf => -[<-]. by eexists; repeat split. }
    subst p op.
    iApply (wp_atom_wrap with "H"); first done.
    iIntros (Q' m) "[H Hm]". iDestruct "H" as (n) "[>Hp HQ]".
    iDestruct (observe (has_type (Vint n) (Tnum sz sgn)) with "Hp") as "#T0".
    iDestruct (load_step with "[$Hp $Hm]") as "(%Hex & %Hdet & Hpt & _ & Hm)"; first done.
    set n' := atom_eval (genv_abi σ) sz sgn f n arg.
    iAssert (has_type (Vint n') (Tnum sz sgn)) as "#T".
    { iApply has_type_prop_has_type_noptr; first done.
      iPureIntro. apply/(has_int_type _ (HA:=GenvAbiFor_refl _ _)). exact: atom_eval_bound. }
    iDestruct (mem_interp_store _ _ false _ _ (Vint n') (Vint n') with "Hm Hpt T")
      as "[%Hex' Hstore]"; first done.
    iModIntro. iSplit.
    { iPureIntro. destruct Hex as [w Hw]. destruct Hex' as [m' Hm'].
      exists m', (Vint (if post then n' else n)), n. rewrite -(Hdet _ Hw). eauto. }
    iIntros "!>" (m' w (n0 & Hw & Hm' & ->)). have [= Hn0] := Hdet _ Hw. subst n0.
    iMod ("Hstore" with "[%]") as "[$ Hpt]"; first exact Hm'.
    iModIntro. iSplit.
    - rewrite /atom_ret_type Hst. by destruct post.
    - iApply "HQ". by iApply (tptsto_primR with "T Hpt").
  Qed.

  #[local] Ltac fetch_triv post f :=
    intros; repeat match goal with x := _ |- _ => subst x end;
    rewrite wp_atom_unseal; iIntros "(_ & H)";
    iApply (fetch_sound _ _ post f with "H"); reflexivity.

  Lemma wp_atom_fetch_add_cst : RULE (@atomics.wp_atom_fetch_add_cst).
  Proof. fetch_triv false Z.add. Qed.
  Lemma wp_atom_fetch_sub_cst : RULE (@atomics.wp_atom_fetch_sub_cst).
  Proof. fetch_triv false Z.sub. Qed.
  Lemma wp_atom_fetch_and_cst : RULE (@atomics.wp_atom_fetch_and_cst).
  Proof. fetch_triv false Z.land. Qed.
  Lemma wp_atom_fetch_xor_cst : RULE (@atomics.wp_atom_fetch_xor_cst).
  Proof. fetch_triv false Z.lxor. Qed.
  Lemma wp_atom_fetch_or_cst : RULE (@atomics.wp_atom_fetch_or_cst).
  Proof. fetch_triv false Z.lor. Qed.
  Lemma wp_atom_fetch_nand_cst : RULE (@atomics.wp_atom_fetch_nand_cst).
  Proof. fetch_triv false (fun a b => Z.lnot (Z.land a b)). Qed.
  Lemma wp_atom_add_fetch_cst : RULE (@atomics.wp_atom_add_fetch_cst).
  Proof. fetch_triv true Z.add. Qed.
  Lemma wp_atom_sub_fetch_cst : RULE (@atomics.wp_atom_sub_fetch_cst).
  Proof. fetch_triv true Z.sub. Qed.
  Lemma wp_atom_and_fetch_cst : RULE (@atomics.wp_atom_and_fetch_cst).
  Proof. fetch_triv true Z.land. Qed.
  Lemma wp_atom_xor_fetch_cst : RULE (@atomics.wp_atom_xor_fetch_cst).
  Proof. fetch_triv true Z.lxor. Qed.
  Lemma wp_atom_or_fetch_cst : RULE (@atomics.wp_atom_or_fetch_cst).
  Proof. fetch_triv true Z.lor. Qed.
  Lemma wp_atom_nand_fetch_cst : RULE (@atomics.wp_atom_nand_fetch_cst).
  Proof. fetch_triv true (fun a b => Z.lnot (Z.land a b)). Qed.

  (** ** The unsupported operations

      [atom_decode] gives [None] for the argument lists of four and six
      values: the machine loops, and the model is [True]. *)

  Lemma decode_len ao ty ws :
    length ws <> 2%nat -> length ws <> 3%nat -> atom_decode ao ty ws = None.
  Proof.
    move=> H2 H3. rewrite /atom_decode. case: (nonraw_type ty) => //.
    destruct ws as [|w1 [|w2 [|w3 [|w4 ws]]]]; simpl in *; try lia; try done; by destruct w1.
  Qed.

  #[local] Ltac atom_none :=
    intros; rewrite wp_atom_unseal /wp_atom_m decode_len; [by iIntros|simpl; lia|simpl; lia].

  Lemma wp_atom_exchange_cst : RULE (@atomics.wp_atom_exchange_cst).
  Proof. atom_none. Qed.
  Lemma wp_atom_compare_exchange_n_cst : RULE (@atomics.wp_atom_compare_exchange_n_cst).
  Proof. atom_none. Qed.
  Lemma wp_atom_compare_exchange_n_cst_bool : RULE (@atomics.wp_atom_compare_exchange_n_cst_bool).
  Proof. atom_none. Qed.
  Lemma wp_atom_compare_exchange_n_cst_weak : RULE (@atomics.wp_atom_compare_exchange_n_cst_weak).
  Proof. atom_none. Qed.
  Lemma wp_atom_compare_exchange_n_cst_weak_bool :
    RULE (@atomics.wp_atom_compare_exchange_n_cst_weak_bool).
  Proof. atom_none. Qed.
  Lemma wp_atom_compare_exchange_cst : RULE (@atomics.wp_atom_compare_exchange_cst).
  Proof. atom_none. Qed.
  Lemma wp_atom_compare_exchange_cst_weak : RULE (@atomics.wp_atom_compare_exchange_cst_weak).
  Proof. atom_none. Qed.

  (** ** The expression [Eatomic] *)

  (** The evaluation of the arguments in the order [nd] ([nd_seqs']). The
      finished arguments are in [acc]. *)
  Lemma atom_args_sound tu tu' ρ ao ty (Q : list val -> FreeTemps.t -> epred) K Φ :
    sub_module tu tu' ->
    forall n pending acc, n = length pending ->
    List.Forall (fun e => nonraw_type (type_of e)) pending ->
    denoteModule tu' -∗
    wp.nd_seqs' n (map (wp_operand_m tu ρ) pending)
      (fun vs F => Q (vacc_insert acc vs) (vacc_free acc F)) -∗
    (∀ acc', Q (vacc_insert acc' nil) (vacc_free acc' 1) -∗
       WPm (Fatom_args tu' ρ ao ty nil acc', K) Φ) -∗
    WPm (Fatom_args tu' ρ ao ty pending acc, K) Φ.
  Proof.
    move=> Hsub. elim=> [|n IH] [|e0 post0] acc //= Hn Hnr; iIntros "#M H HK".
    - by iApply ("HK" with "H").
    - iApply mwp_pure; first done.
      { eexists. exists nil, e0, post0. split; first done. reflexivity. }
      iIntros "!>" (c' (pre & e & post & Hsplit & ->)).
      iSpecialize ("H" $! (map (wp_operand_m tu ρ) pre) (map (wp_operand_m tu ρ) post)
                     (wp_operand_m tu ρ e) with "[%]").
      { by rewrite -(map_cons (wp_operand_m tu ρ)) Hsplit map_app. }
      rewrite /wp.Mbind /wp.Mmap length_map -map_app.
      rewrite Hsplit Forall_app Forall_cons in Hnr. destruct Hnr as (Hpre & He & Hpost).
      iApply ("H" $! tu' with "[//] M"). iIntros (v f) "_ H". iIntros (w Hw).
      rewrite -(val_related_nonraw _ _ _ He Hw). wp_tau.
      iApply (IH (pre ++ post) ((length pre, v, f) :: acc) with "M H HK").
      + move: Hn (f_equal length Hsplit). rewrite !length_app /=. lia.
      + by apply Forall_app.
  Qed.

  Lemma wp_operand_atomic : RULE (@atomics.wp_operand_atomic).
  Proof.
    intros tu ρ ao es ty Q. rewrite wp_operand_unseal.
    iIntros "H" (tu' Hsub) "#M". iIntros (K Φ) "HK".
    have Hacc : get_acc_type ao ty (map type_of es) = atom_acc_type es.
    { by destruct es as [|e es]. }
    rewrite Hacc. destruct (atom_acc_type es) as [acc|] eqn:Ha; last by iDestruct "H" as "[]".
    destruct (forallb (fun e => nonraw_type (type_of e)) es) eqn:Hnr;
      last by iApply mwp_loop; rewrite /= Ha Hnr.
    destruct (ty_eq (type_of (Eatomic ao es ty)) (atom_ret_type ao acc)) eqn:Hret;
      last by iApply mwp_loop; rewrite /= Ha Hnr Hret.
    iApply mwp_tau; first by rewrite /= Ha Hnr Hret. iNext.
    rewrite /wp.eval /wp.nd_seqs.
    iApply (atom_args_sound _ _ _ _ _ (fun vs free => wp_atom (resolve:=σ) ⊤ ao acc vs (fun v => Q v free)) _ _ Hsub (length (map (wp_operand_m tu ρ) es)) es nil
              with "M H"); first by rewrite length_map.
    { apply forallb_True. by rewrite Hnr. }
    iIntros (acc') "H". wp_tau. rewrite wp_atom_unseal /wp_atom_m.
    destruct (atom_decode ao acc (vacc_insert acc' [])) as [op|] eqn:Hd;
      last by iApply mwp_loop; rewrite /= Hd.
    iApply mwp_atom; first by rewrite /= Hd.
    iIntros (m) "Hm". iMod ("H" with "Hm") as "[$ H]". iIntros "!> !>" (m' w Hs).
    iMod ("H" with "[//]") as "($ & T & Q)". iModIntro.
    iDestruct (has_type_has_type_prop with "T") as %Ht.
    rewrite (init_checked_defined _ w w) //.
    iApply ("HK" with "[T] Q"); last done.
    iApply (has_type_ty_eq _ (atom_ret_type ao acc)); [exact: Is_true_true_2 _ Hret|done].
  Qed.
End with_cpp.

End atomic_sound_F.
