(*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)

(** * Soundness of the rules for bit-fields

Each lemma of this file has the statement of an axiom of
[logic/expr_bitfield.v] ([RULE]). The proof uses the model of the weakest
preconditions ([WpModel]).

The machine evaluates a glvalue that can be a bit-field in the focus [Fbf]
([plan_bf]). The result is [Rbf p od free]: the bit-field [d] of the object
at [p] if [od = Some d], else the ordinary object at [p]. The machine reads
and writes a bit-field with [mem_bf_load] and [Abf_store]; the laws
[mem_interp_bf_load] and [mem_interp_bf_store] connect them to [bitfieldsR].
A frame that reads or writes the bit-field [d] checks it ([bf_ok]: the
program describes [d], and the width of [d] is not zero), and it loops if
the check fails. The machine reduces each stored value to the width of the
bit-field ([bitfield.trunc]), as the rules do.

The machine supports the glvalue forms ([Ebitfield], [Ebf_glvalue],
[Ebf_andclean], [Ebf_comma], [Ebf_if]), the plain assignment
([Ebf_assign]) and the load ([Cl2r_bitfield]). It loops on [Ebf_assign_op],
[Ebf_preinc], [Ebf_predec], [Ebf_postinc] and [Ebf_postdec]; their rules
hold vacuously (see the end of this file).

The machine does not create objects with bit-fields: the class of such an
object is not a class of [struct_fields]. The access rules are sound
independently: they consume the [bitfieldsR] of the program. *)

Require Import skylabs.iris.extra.proofmode.proofmode.
Require Import skylabs.iris.extra.bi.errors.

Require Import skylabs.lang.cpp.logic.
Require Import skylabs.lang.cpp.model.opsem.sound_base.
Require Import skylabs.lang.cpp.model.opsem.aux_sound.
Require Import skylabs.lang.cpp.model.opsem.expr_binop_sound.
Require Import skylabs.lang.cpp.model.opsem.expr_agg_sound.

Module Type bitfield_sound_F (Import Mem : OPSEM_MEM) (Import Env : OPSEM_ENV Mem)
    (Import aux_sound : aux_sound_F Mem Env)
    (Import expr_binop_sound : expr_binop_sound_F Mem Env)
    (Import expr_agg_sound : expr_agg_sound_F Mem Env).
Import Env.WPE Env.const Env.builtins Env.cptr Env.destroy Env.initializers Env.call Env.func Env.atomics Env.E Env.S Env.E__newdelete Env.E__bitfield.

#[local] Set Printing Coercions.

(** ** Values of bit-fields *)

(** The facts that [bitfield_expr.info_ok] gives. *)
Lemma info_ok_inv target info ty :
  bitfield_expr.info_ok target info ty = true ->
  exists sz, drop_qualifiers ty = Tnum sz info.(bf_signed) /\
    (info.(bf_width) <> 0)%N /\
    (info.(bf_width) <= bitsize.bitsN (int_rank.bitsize target sz))%N.
Proof.
  rewrite /bitfield_expr.info_ok => /andb_true_iff [/bool_decide_eq_true_1 Hd H].
  rewrite Hd. destruct (drop_qualifiers (bf_type info)); try discriminate H.
  move: H => /andb_true_iff [/andb_true_iff
    [/bool_decide_eq_true_1 Hs /bool_decide_eq_true_1 Hw] /bool_decide_eq_true_1 Hle].
  subst. by eauto.
Qed.

Lemma info_ok_arith target info ty : bitfield_expr.info_ok target info ty = true -> arith_type ty.
Proof. move=> /info_ok_inv [sz [Hd _]]. by rewrite /arith_type Hd. Qed.

(** A value in the range of a bit-field is a value of the declared type of
    the bit-field. *)
Lemma in_range_bound (s : signed) (w : N) (B : bitsize) (z : Z) :
  (w <> 0)%N -> (w <= bitsize.bitsN B)%N -> bitfield.in_range s w z ->
  bitsize.bound B s z.
Proof.
  move=> Hw Hle.
  rewrite /bitfield.in_range /bitsize.bound /bitsize.min_val /bitsize.max_val
    /bits_min_val /bits_max_val.
  have Hmono : forall a b : Z, (0 <= a <= b)%Z -> (2 ^ a <= 2 ^ b)%Z.
  { move=> a b Hab. apply Z.pow_le_mono_r; lia. }
  destruct s => -[H1 H2].
  - have := Hmono (Z.of_N w - 1)%Z (Z.of_N (bitsize.bitsN B) - 1)%Z ltac:(lia). lia.
  - have := Hmono (Z.of_N w) (Z.of_N (bitsize.bitsN B)) ltac:(lia). lia.
Qed.

Lemma info_ok_has_type_prop {σ : genv} info ty z :
  bitfield_expr.info_ok (genv_abi σ) info ty = true ->
  bitfield.in_range info.(bf_signed) info.(bf_width) z ->
  has_type_prop (Vint z) ty.
Proof.
  move=> /info_ok_inv [sz [Hd [Hw Hle]]] Hr.
  apply has_type_prop_drop_qualifiers. rewrite Hd. apply/(has_int_type _ (HA:=GenvAbiFor_refl _ _)).
  exact: in_range_bound.
Qed.

(** The facts that [bf_ok] gives. *)
Lemma bf_ok_inv (σ : genv) d :
  bf_ok σ d = true ->
  bitfield_lookup (genv_tu σ) d.(bfd_cls) d.(bfd_field) = Some d.(bfd_info) /\
  (d.(bfd_info).(bf_width) <> 0)%N.
Proof. by move=> /andb_true_iff [/bool_decide_eq_true_1 ? /bool_decide_eq_true_1 ?]. Qed.

(** A machine value that represents an integer is that integer or a raw
    byte. *)
Lemma val_related_Vint_Vint {σ : genv} ty z z' :
  val_related ty (Vint z) (Vint z') -> z' = z.
Proof. move=> H. symmetry. apply: (val_related_Vint_det ty z z' (Vint z') H). constructor. Qed.

Lemma val_related_Vint_inv {σ : genv} ty z w :
  val_related ty (Vint z) w -> w = Vint z \/ exists raw, w = Vraw raw.
Proof.
  move=> H. remember (Vint z) as v eqn:Hv.
  induction H; subst; try done; auto; by eauto.
Qed.

(** ** Lifting lemmas *)

Section lifting.
  Context {thread_info : biIndex} {Σ : gFunctors} {CL : cpp_logic thread_info Σ}.
  Context {σ : genv} {MM : MachineMem} {SI : StateInterp σ}.

  (** The store to a bit-field ([Abf_store]). *)
  Lemma mwp_bf_store c (p : ptr) cls run f info z c' cs mm Φ :
    plan σ c = Abf_store p cls run f z c' ->
    cs !! f = Some false ->
    bitfield_lookup (genv_tu σ) cls f = Some info ->
    bitfield.in_range info.(bf_signed) info.(bf_width) z ->
    p |-> bitfieldsR cls run 1 cs mm -∗
    ▷ (p |-> bitfieldsR cls run 1 cs (<[f := z]> mm) -∗ WPm c' Φ) -∗
    WPm c Φ.
  Proof.
    iIntros (Hp Hc Hl Hr) "Hp H". iApply mwp_lift; first by rewrite Hp.
    iIntros (m) "Hm".
    iDestruct (mem_interp_bf_store with "Hm Hp") as "[%Hred Hstore]"; [done..|].
    iApply fupd_mask_intro; first set_solver. iIntros "Hclose".
    iSplit. { iPureIntro. destruct Hred as [m' ?]. exists c', m'. by rewrite /mstep Hp. }
    iIntros "!>" (c1 m'). rewrite /mstep Hp /=. iIntros ([Hs ->]).
    iMod "Hclose" as "_". iMod ("Hstore" $! m' with "[//]") as "[$ Hp]".
    iModIntro. by iApply "H".
  Qed.

  (** The load of a bit-field ([mem_bf_load]). *)
  Lemma mwp_bf_load c (p : ptr) cls run f q cs mm z (k : Z -> cfg) Φ :
    plan σ c = Amem (fun m c' => exists z', mem_bf_load σ m p cls run f z' /\ c' = k z') ->
    mm !! f = Some z ->
    p |-> bitfieldsR cls run q cs mm ∧ ▷ WPm (k z) Φ ⊢ WPm c Φ.
  Proof.
    iIntros (Hp Hz) "H". iApply (mwp_mem _ _ (k z)); first exact: Hp.
    iSplit; last by iDestruct "H" as "[_ $]".
    iIntros (m) "Hm". iDestruct "H" as "[B _]".
    iDestruct (mem_interp_bf_load with "Hm B") as %[[z' Hz'] Huniq]; first exact: Hz.
    iPureIntro. split.
    - exists z. split; last done. by rewrite -(Huniq _ Hz').
    - move=> c' [z'' [Hl ->]]. by rewrite (Huniq _ Hl).
  Qed.

End lifting.

Section with_cpp.
  Context {thread_info : biIndex} {Σ : gFunctors} {CL : cpp_logic thread_info Σ}.
  Context {σ : genv}.

  (** The statement of the axiom [ax] of BRiCk. *)
  #[local] Notation RULE ax :=
    ltac:(let T := type of (ax thread_info Σ CL σ) in exact T) (only parsing).

  Lemma bf_language_version_sub tu tu' :
    sub_module tu tu' -> language_version tu' = language_version tu.
  Proof. move=> Hsub. by rewrite /language_version (abi_compat _ _ Hsub). Qed.

  (** A value of a bit-field is in its range. *)
  Lemma bf_value_in_range (p : ptr) d q cs mm z :
    bf_ok σ d = true -> mm !! d.(bfd_field) = Some z ->
    p |-> bitfieldsR d.(bfd_cls) d.(bfd_info).(bf_run) q cs mm ⊢
    [| bitfield.in_range d.(bfd_info).(bf_signed) d.(bfd_info).(bf_width) z |].
  Proof.
    move=> /bf_ok_inv [Hl _] Hz. iIntros "B".
    iDestruct (bitfieldsR_wf_at with "B") as %(_ & _ & Hwf).
    iPureIntro. destruct (Hwf _ _ Hz) as [info [Hl' Hr]].
    rewrite Hl in Hl'. by case: Hl' => ->.
  Qed.

  (** The result of [Fbf]. *)
  Definition bf_post (r : ptr * option bf_designator) (x : res) : mpred :=
    ∃ free, [| x = Rbf r.1 r.2 free |].

  Lemma mrun_bf tu tu' ρ e :
    sub_module tu tu' ->
    mrun (denoteModule tu') (Fbf tu' ρ e) bf_post (wp_bitfield_glval_m tu ρ e).
  Proof.
    move=> Hsub Q K Φ. iIntros "#M H HK". iApply ("H" $! tu' with "[//] M").
    iIntros (p od free) "Q".
    iApply ("HK" $! (p, od) (Rbf p od free) with "[] Q"). by iExists free.
  Qed.

  (** The store of the value [w] to the bit-field [d], reduced to its
      width ([KFbf_store]). *)
  Lemma bf_store_sound (p : ptr) d cs mm ty w z r (R : mpred) K Φ :
    val_related ty (Vint z) w ->
    cs !! d.(bfd_field) = Some false ->
    p |-> bitfieldsR d.(bfd_cls) d.(bfd_info).(bf_run) 1 cs mm -∗
    (p |-> bitfieldsR d.(bfd_cls) d.(bfd_info).(bf_run) 1 cs
       (<[d.(bfd_field) := bitfield.trunc d.(bfd_info).(bf_signed) d.(bfd_info).(bf_width) z]> mm)
     -∗ R) -∗
    (R -∗ WPm (Fret r, K) Φ) -∗
    WPm (Fret (Rval w 1), KFbf_store p d r :: K) Φ.
  Proof.
    iIntros (Hw Hcs) "B HR HK".
    destruct (val_related_Vint_inv _ _ _ Hw) as [->|[raw ->]];
      last by iApply mwp_loop.
    destruct (bf_ok σ d) eqn:Hok; last by iApply mwp_loop; rewrite /= Hok.
    have [Hl Hw0] := bf_ok_inv _ _ Hok.
    iApply (mwp_bf_store with "B"); [by rewrite /= Hok|done|exact: Hl|..].
    { exact: bitfield.trunc_in_range. }
    iIntros "!> B". iApply "HK". by iApply "HR".
  Qed.

  (** ** Glvalues *)

  Lemma wp_bitfield_glval_member : RULE (@E__bitfield.wp_bitfield_glval_member).
  Proof.
    intros tu ρ arrow a f ty vc cv cls info Q Hagg Hlk Hok.
    rewrite wp_bitfield_glval_unseal.
    iIntros "H" (tu' Hsub) "#M". iIntros (K Φ) "HK".
    have Hlk' := bitfield.bitfield_lookup_sub_module _ _ _ _ _ Hsub Hlk.
    rewrite /read_arrow. destruct arrow.
    - destruct (unptr (drop_qualifiers (type_of a))) as [t|] eqn:Ht;
        last by iDestruct "H" as "[]".
      iApply mwp_tau; first by cbn [plan plan_bf]; rewrite Hagg /= Hlk' Hok /plan_arrow Ht. iNext.
      rewrite wp_operand_unseal. iApply ("H" $! tu' with "[//] M").
      iIntros (v free) "_ H". iIntros (w Hw).
      destruct v; try by iDestruct "H" as "[]".
      rewrite (agg_val_related_ptr _ _ _ Hw). iDestruct "H" as "[#R H]".
      iApply (mwp_mem_ref with "R"); first by cbn [plan plan_ret]; rewrite ?Ht.
      { move=> mm Hm. split; first done. by move=> c' [_ ->]. }
      iIntros "!>". by iApply "HK".
    - rewrite /wp_glval. destruct (valcat_of a) eqn:Hvc.
      2: by iApply mwp_loop; cbn [plan plan_bf]; rewrite Hagg /= Hlk' Hok /plan_arrow /glval_cat Hvc.
      all: iApply mwp_tau; first by cbn [plan plan_bf]; rewrite Hagg /= Hlk' Hok /plan_arrow /glval_cat Hvc.
      all: iNext; rewrite ?wp_lval_unseal ?wp_xval_unseal.
      all: iApply ("H" $! tu' with "[//] M"); iIntros (p free) "_ H".
      all: wp_tau; by iApply "HK".
  Qed.

  Lemma wp_bitfield_glval_glvalue : RULE (@E__bitfield.wp_bitfield_glval_glvalue).
  Proof.
    intros tu ρ e Q. rewrite wp_bitfield_glval_unseal /wp_glval.
    iIntros "H" (tu' Hsub) "#M". iIntros (K Φ) "HK".
    destruct (valcat_of e) eqn:Hvc.
    2: by iApply mwp_loop; rewrite /= /glval_cat Hvc.
    all: iApply mwp_tau; first by rewrite /= /glval_cat Hvc.
    all: iNext; rewrite ?wp_lval_unseal ?wp_xval_unseal.
    all: iApply ("H" $! tu' with "[//] M"); iIntros (p free) "_ Q".
    all: wp_tau; by iApply "HK".
  Qed.

  Lemma wp_bitfield_glval_clean : RULE (@E__bitfield.wp_bitfield_glval_clean).
  Proof.
    intros tu ρ e Q. rewrite wp_bitfield_glval_unseal.
    iIntros "H" (tu' Hsub) "#M". iIntros (K Φ) "HK".
    wp_tau. iApply ("H" $! tu' with "[//] M"). iIntros (p od free) "H".
    wp_tau. iApply (interp_sound with "M H"); first done.
    iIntros "Q". wp_tau. iApply ("HK" with "Q").
  Qed.

  Lemma wp_bitfield_glval_comma : RULE (@E__bitfield.wp_bitfield_glval_comma).
  Proof.
    intros tu ρ e1 e2 Q. rewrite wp_bitfield_glval_unseal.
    iIntros "H" (tu' Hsub) "#M". iIntros (K Φ) "HK".
    wp_tau. iApply (discard_sound with "M H"); first done.
    iIntros (free1) "H". wp_tau.
    iApply ("H" $! tu' with "[//] M"). iIntros (p od free2) "Q".
    wp_tau. iApply ("HK" with "Q").
  Qed.

  Lemma wp_bitfield_glval_condition : RULE (@E__bitfield.wp_bitfield_glval_condition).
  Proof.
    intros tu ρ ty tst th el Q. rewrite wp_bitfield_glval_unseal wp_operand_unseal.
    iIntros "H" (tu' Hsub) "#M". iIntros (K Φ) "HK".
    wp_tau.
    iApply ("H" $! tu' with "[//] M"). iIntros (v free) "_ H". iIntros (w Hw).
    destruct (is_true v) as [b|] eqn:Hb; last by iDestruct (ERROR_elim with "H") as "[]".
    iApply (truth_sound _ v w b); [done|done|done|]. iNext.
    destruct b.
    - iApply ("H" $! tu' with "[//] M"). iIntros (p od free') "Q". wp_tau.
      iApply ("HK" with "Q").
    - iApply ("H" $! tu' with "[//] M"). iIntros (p od free') "Q". wp_tau.
      iApply ("HK" with "Q").
  Qed.

  (** ** Assignment *)

  Lemma wp_bitfield_glval_assign : RULE (@E__bitfield.wp_bitfield_glval_assign).
  Proof.
    intros tu ρ ty l r Q. rewrite wp_bitfield_glval_unseal wp_operand_unseal.
    iIntros "H" (tu' Hsub) "#M". iIntros (K Φ) "HK".
    destruct (bool_decide (erase_qualifiers (type_of r) = erase_qualifiers ty)) eqn:Hr;
      last by iApply mwp_loop; rewrite /= Hr.
    move: Hr => /bool_decide_eq_true Hr.
    iApply (eval2_sound with "M H"); [exact: mrun_bf|exact: mrun_operand| |].
    { by rewrite /= bool_decide_true // (bf_language_version_sub _ _ Hsub). }
    iIntros ([p od] rv r1 r2 free) "[%f1 %H1] [#T2 %H2] H".
    destruct H2 as (w & f2 & -> & Hw). simpl in H1; subst r1.
    destruct od as [d|].
    - (* A bit-field: the value is reduced to the width. *)
      iDestruct "H" as (z cs mm) "(-> & %Hcs & B & HQ)".
      wp_tau.
      iApply (bf_store_sound with "B HQ"); [exact: Hw|exact: Hcs|].
      iIntros "Q". by iApply "HK".
    - (* An ordinary object: the store of [Oassign]. *)
      destruct (scalar_type (erase_qualifiers ty)) as [[ty' c]|] eqn:Hs;
        last by iApply mwp_loop; rewrite /= Hs.
      iDestruct "H" as "[A HQ]".
      iDestruct (_at_anyR_scalar with "A") as (v0) "A"; first done.
      move: (Hs) => /scalar_type_erased [? [? _]]; subst.
      iApply (mwp_store _ _ _ _ _ _ v0 rv with "[] A").
      { by rewrite /= Hs. }
      { by rewrite -Hr -val_related_erase. }
      { iApply (has_type_ty_eq _ (type_of r)); last iExact "T2".
        apply bool_decide_pack. by rewrite erase_qualifiers_idemp Hr. }
      iIntros "!> A". iApply "HK". iApply "HQ". done.
  Qed.

  (** ** Unsupported forms

  The machine loops on compound assignments, increments and decrements of
  glvalues that can be bit-fields ([plan_bf], [plan_operand]). Each of these
  rules holds vacuously. *)

  Lemma wp_bitfield_glval_bop_assign : RULE (@E__bitfield.wp_bitfield_glval_bop_assign).
  Proof.
    intros. rewrite wp_bitfield_glval_unseal.
    iIntros "_" (tu' Hsub) "#M". iIntros (K Φ) "HK". by iApply mwp_loop.
  Qed.

  Lemma wp_bitfield_glval_preinc : RULE (@E__bitfield.wp_bitfield_glval_preinc).
  Proof.
    intros. rewrite /bf_pre_op wp_bitfield_glval_unseal.
    iIntros "_" (tu' Hsub) "#M". iIntros (K Φ) "HK". by iApply mwp_loop.
  Qed.

  Lemma wp_bitfield_glval_predec : RULE (@E__bitfield.wp_bitfield_glval_predec).
  Proof.
    intros. rewrite /bf_pre_op wp_bitfield_glval_unseal.
    iIntros "_" (tu' Hsub) "#M". iIntros (K Φ) "HK". by iApply mwp_loop.
  Qed.

  Lemma wp_operand_postinc_bitfield : RULE (@E__bitfield.wp_operand_postinc_bitfield).
  Proof.
    intros. rewrite wp_operand_unseal.
    iIntros "_" (tu' Hsub) "#M". iIntros (K Φ) "HK". by iApply mwp_loop.
  Qed.

  Lemma wp_operand_postdec_bitfield : RULE (@E__bitfield.wp_operand_postdec_bitfield).
  Proof.
    intros. rewrite wp_operand_unseal.
    iIntros "_" (tu' Hsub) "#M". iIntros (K Φ) "HK". by iApply mwp_loop.
  Qed.

  (** ** Load *)

  Lemma wp_operand_cast_l2r_bitfield : RULE (@E__bitfield.wp_operand_cast_l2r_bitfield).
  Proof.
    intros tu ρ e Q. rewrite wp_operand_unseal wp_bitfield_glval_unseal.
    iIntros "H" (tu' Hsub) "#M". iIntros (K Φ) "HK".
    destruct (static_ok VCo (Ecast Cl2r_bitfield e)) eqn:Hok;
      last by iApply mwp_loop; rewrite /= Hok.
    have Hty : ty_eq (type_of (Ecast Cl2r_bitfield e)) (type_of e) by apply Is_true_true.
    have Hty' : ty_eq (type_of (Ecast Cl2r_bitfield e)) (erase_qualifiers (type_of e))
      by exact: ty_eq_trans Hty (ty_eq_erase_r _).
    iApply mwp_tau; first by rewrite /= Hok. iNext.
    iApply ("H" $! tu' with "[//] M"). iIntros (p od free) "H".
    destruct od as [d|].
    - destruct (bf_ok σ d && bitfield_expr.info_ok (genv_abi σ) d.(bfd_info) (erase_qualifiers (type_of e)))
        eqn:Hg; last by iApply mwp_loop; rewrite /= Hg.
      move: Hg => /andb_true_iff [Hbf Hinfo].
      iDestruct "H" as (q cs mm z) "H".
      iAssert [| mm !! d.(bfd_field) = Some z |]%I as %Hz.
      { by iDestruct "H" as "[(_ & % & _) _]". }
      iAssert [| bitfield.in_range d.(bfd_info).(bf_signed) d.(bfd_info).(bf_width) z |]%I
        as %Hr.
      { iDestruct "H" as "[(B & _) _]". by iApply (bf_value_in_range with "B"). }
      iApply (mwp_bf_load _ _ _ _ _ _ _ _ z (fun z => (Fret (Rval (Vint z) free), K)));
        [by rewrite /= Hbf Hinfo|exact: Hz|].
      iSplit; first by iDestruct "H" as "[(B & _) _]".
      iDestruct "H" as "[_ Q]". iNext. iApply ("HK" with "[] Q").
      + iApply (has_type_ty_eq _ _ _ Hty').
        iApply has_type_prop_has_type_noptr; first exact: arith_type_nonptr (info_ok_arith _ _ _ Hinfo).
        iPureIntro. exact: info_ok_has_type_prop Hinfo Hr.
      + iPureIntro. constructor.
    - (* An ordinary object: the load of [KFl2r]. *)
      wp_tau. iDestruct "H" as (v) "H".
      iApply (mwp_load _ _ _ _ v); first done.
      iSplit.
      + iDestruct "H" as "[H _]". iDestruct "H" as (q) "[H _]".
        iDestruct (initializedR_tptstoR_acc with "H") as (v') "(% & H & _)".
        iExists q, v'. by iFrame.
      + iAssert (has_type v (erase_qualifiers (type_of e))) as "#T".
        { iDestruct "H" as "[H _]". iDestruct "H" as (q) "[H _]".
          iApply (observe with "H"). }
        iDestruct (has_type_has_type_prop with "T") as %Hp.
        iDestruct "H" as "[_ Q]". iIntros "!>" (w Hw).
        rewrite (init_checked_defined _ v w) //.
        iApply ("HK" with "[] Q").
        * by iApply (has_type_ty_eq _ _ _ Hty').
        * iPureIntro. apply: val_related_ty_eq Hw. exact: ty_eq_sym.
  Qed.
End with_cpp.

End bitfield_sound_F.
