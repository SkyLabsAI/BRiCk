(*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)

(** * Lemmas for the soundness proofs of the rules of BRiCk *)

Require Import skylabs.iris.extra.proofmode.proofmode.

Require Import skylabs.lang.cpp.logic.
Require Export skylabs.lang.cpp.model.opsem.machine.
Require Export skylabs.lang.cpp.model.opsem.state_interp.
Require Export skylabs.lang.cpp.model.opsem.wp_model.
Require Export skylabs.lang.cpp.model.opsem.opsem_env.

#[local] Set Printing Coercions.

(** ** Types up to qualifiers *)

Lemma ty_eq_erase t1 t2 : ty_eq t1 t2 -> erase_qualifiers t1 = erase_qualifiers t2.
Proof. rewrite /ty_eq. by move=> /bool_decide_unpack. Qed.

Lemma ty_eq_refl t : ty_eq t t.
Proof. rewrite /ty_eq. exact: bool_decide_pack. Qed.

Lemma ty_eq_sym t1 t2 : ty_eq t1 t2 -> ty_eq t2 t1.
Proof. rewrite /ty_eq => /bool_decide_unpack ?. exact: bool_decide_pack. Qed.

Lemma ty_eq_trans t1 t2 t3 : ty_eq t1 t2 -> ty_eq t2 t3 -> ty_eq t1 t3.
Proof.
  rewrite /ty_eq => /bool_decide_unpack ? /bool_decide_unpack ?.
  apply bool_decide_pack. congruence.
Qed.

Lemma ty_eq_erase_l t : ty_eq (erase_qualifiers t) t.
Proof. rewrite /ty_eq. apply bool_decide_pack. by rewrite erase_qualifiers_idemp. Qed.

Lemma ty_eq_erase_r t : ty_eq t (erase_qualifiers t).
Proof. apply ty_eq_sym, ty_eq_erase_l. Qed.

Lemma ty_eq_drop_l t : ty_eq (drop_qualifiers t) t.
Proof. rewrite /ty_eq. apply bool_decide_pack. by rewrite erase_drop_qualifiers. Qed.

Lemma ty_eq_drop_r t : ty_eq t (drop_qualifiers t).
Proof. apply ty_eq_sym, ty_eq_drop_l. Qed.

(** ** Enumerations *)

(** The type is not an enumeration. *)
Definition not_enum (t : type) : Prop := forall nm, t <> Tenum nm.

Section val_related.
  Context {σ : genv}.

  (** A value of a type of [init_checked] is not [Vundef]. *)
  Lemma init_checked_not_undef ty v w :
    init_checked ty -> has_type_prop v ty -> val_related ty v w -> w <> Vundef.
  Proof.
    move=> Hi Ht Hr Hw. subst w. symmetry in Hr. apply val_related_Vundef in Hr.
    subst v. apply has_type_prop_drop_qualifiers in Ht. move: Hi Ht.
    rewrite /init_checked. destruct (drop_qualifiers ty) => //= _.
    all: first
      [ by move=> /has_type_prop_pointer [? ?]
      | by move=> /has_type_prop_ref [? [? ?]]
      | by move=> /has_type_prop_rv_ref [? [? ?]]
      | by move=> /has_int_type' [[? [? ?]]|[? [? ?]]]
      | by move=> /has_type_prop_char [? [? ?]]
      | by move=> /has_type_prop_bool [? ?]
      | by move=> /has_type_prop_nullptr
      | by move=> /has_type_prop_float [[? ?]|?] ].
  Qed.

  Lemma val_related_drop ty v w :
    val_related ty v w <-> val_related (drop_qualifiers ty) v w.
  Proof.
    split.
    - induction 1; simpl; try by constructor.
      done.
    - induction ty; simpl; try done. move=> H. constructor. auto.
  Qed.

  Lemma val_related_erase ty v w :
    val_related ty v w <-> val_related (erase_qualifiers ty) v w.
  Proof.
    split.
    - induction 1; simpl; try by constructor.
      done.
    - move: v w. induction ty => v w /=; try done;
        try (by move=> H; inversion H; subst; constructor; auto).
  Qed.

  Lemma val_related_ty_eq t1 t2 v w :
    ty_eq t1 t2 -> val_related t1 v w -> val_related t2 v w.
  Proof.
    move=> /ty_eq_erase Heq. rewrite (val_related_erase t1) (val_related_erase t2).
    by rewrite Heq.
  Qed.
End val_related.

Section with_cpp.
  Context `{!cpp_logic thread_info Σ} {σ : genv} {MM : MachineMem} {SI : StateInterp σ}.

  Lemma has_type_ty_eq t1 t2 v : ty_eq t1 t2 -> has_type v t1 ⊣⊢ has_type v t2.
  Proof.
    move=> /ty_eq_erase Heq.
    by rewrite (has_type_erase_qualifiers t1) (has_type_erase_qualifiers t2) Heq.
  Qed.

  Lemma reference_to_ty_eq t1 t2 p : ty_eq t1 t2 -> reference_to t1 p ⊣⊢ reference_to t2 p.
  Proof.
    move=> /ty_eq_erase Heq.
    by rewrite (reference_to_erase t1) (reference_to_erase t2) Heq.
  Qed.

  (** ** Machine computations

  [mrun P f post wpx]: under the persistent assumption [P], the focus [f]
  implements the computation [wpx] of the logic. It delivers a result [r]
  for [t] such that [post t r]. *)
  Definition mrun {T} (P : mpred) (f : focus) (post : T -> res -> mpred)
      (wpx : (T -> FreeTemps -> epred) -> mpred) : Prop :=
    forall Q K Φ,
      P ⊢ wpx Q -∗
          (∀ t r, post t r -∗ Q t (res_free r) -∗ WPm (Fret r, K) Φ) -∗
          WPm (f, K) Φ.

  Definition operand_post (ty : type) (v : val) (r : res) : mpred :=
    has_type v ty ∗ ∃ w free, [| r = Rval w free /\ val_related ty v w |].

  Definition glval_post (ty : type) (p : ptr) (r : res) : mpred :=
    reference_to ty p ∗ ∃ free, [| r = Rloc p free |].

  Lemma mrun_operand tu tu' ρ e :
    sub_module tu tu' ->
    mrun (denoteModule tu') (Feval VCo tu' ρ e) (operand_post (type_of e))
      (wp_operand_m tu ρ e).
  Proof.
    move=> Hsub Q K Φ. iIntros "#M H HK". iApply ("H" $! tu' with "[//] M").
    iIntros (v free) "T Q". iIntros (w Hw).
    iApply ("HK" $! v (Rval w free) with "[T] Q"). iFrame "T". by iExists w, free.
  Qed.

  Lemma mrun_glval vc tu tu' ρ e :
    sub_module tu tu' ->
    mrun (denoteModule tu') (Feval vc tu' ρ e) (glval_post (type_of e))
      (wp_glval_m vc tu ρ e).
  Proof.
    move=> Hsub Q K Φ. iIntros "#M H HK". iApply ("H" $! tu' with "[//] M").
    iIntros (p free) "T Q".
    iApply ("HK" $! p (Rloc p free) with "[T] Q"). iFrame "T". by iExists free.
  Qed.

  (** The evaluation of two computations ([eval2] and [plan2]). *)
  Lemma eval2_sound {T U} (P : mpred) `{!Persistent P} eo f1 f2
      (post1 : T -> res -> mpred) (post2 : U -> res -> mpred) wp1 wp2 o c K Φ Q :
    mrun P f1 post1 wp1 -> mrun P f2 post2 wp2 ->
    plan σ c = plan2 eo f1 f2 o K ->
    P -∗ eval2 eo wp1 wp2 Q -∗
    (∀ t1 t2 r1 r2 free, post1 t1 r1 -∗ post2 t2 r2 -∗ Q (t1, t2) free -∗
       WPm (Fapply2 o r1 r2 free, K) Φ) -∗
    WPm c Φ.
  Proof.
    move=> H1 H2 Hp. iIntros "#P H HK".
    have Hl : forall Q', P ⊢
      wp1 (fun v1 f1' => wp2 (fun v2 f2' => Q' v1 v2 (f2' >*> f1')%free)) -∗
      (∀ t1 t2 r1 r2 free, post1 t1 r1 -∗ post2 t2 r2 -∗ Q' t1 t2 free -∗
         WPm (Fapply2 o r1 r2 free, K) Φ) -∗
      ▷ WPm (f1, KF2fst true f2 o :: K) Φ.
    { move=> Q'. iIntros "#P H HK !>". iApply (H1 with "P H"). iIntros (t1 r1) "T1 H".
      iApply mwp_tau; first done. iNext. iApply (H2 with "P H"). iIntros (t2 r2) "T2 H".
      iApply mwp_tau; first done. iNext. iApply ("HK" with "T1 T2 H"). }
    have Hr : forall Q', P ⊢
      wp2 (fun v2 f2' => wp1 (fun v1 f1' => Q' v1 v2 (f1' >*> f2')%free)) -∗
      (∀ t1 t2 r1 r2 free, post1 t1 r1 -∗ post2 t2 r2 -∗ Q' t1 t2 free -∗
         WPm (Fapply2 o r1 r2 free, K) Φ) -∗
      ▷ WPm (f2, KF2fst false f1 o :: K) Φ.
    { move=> Q'. iIntros "#P H HK !>". iApply (H2 with "P H"). iIntros (t2 r2) "T2 H".
      iApply mwp_tau; first done. iNext. iApply (H1 with "P H"). iIntros (t1 r1) "T1 H".
      iApply mwp_tau; first done. iNext. iApply ("HK" with "T1 T2 H"). }
    destruct eo; rewrite /plan2 in Hp; simpl.
    - iApply mwp_choice; first done.
      iSplit.
      + iDestruct "H" as "[H _]". iApply (Hl (fun a b => Q (a, b)) with "P H HK").
      + iDestruct "H" as "[_ H]". iApply (Hr (fun a b => Q (a, b)) with "P H HK").
    - iApply mwp_tau; first done.
      iApply (Hl (fun a b => Q (a, b)) with "P H HK").
    - iApply mwp_tau; first done.
      iApply (Hr (fun a b => Q (a, b)) with "P H HK").
  Qed.

  (** The conversion of an operand to [bool] ([wp_test] and [truth]). *)
  Lemma truth_sound {MD : MachineDet} ty v w b c k Φ :
    plan σ c = truth σ ty w k ->
    val_related ty v w -> is_true v = Some b ->
    ▷ WPm (k b) Φ ⊢ WPm c Φ.
  Proof.
    move=> Hp Hw Hb. apply: mwp_pure_det; first done.
    - exists b. split; last done. by exists v.
    - move=> c' [b' [Hb' ->]].
      suff -> : b' = b by done.
      apply: m_truth_det; first exact: Hb'. by exists v.
  Qed.

  (** The step of [KFany_nan]. *)
  Lemma any_nan_sound ty v free K Φ :
    has_type_prop v ty ->
    ▷ (∀ v', [| float_result v v' |] -∗ [| has_type_prop v' ty |] -∗
         WPm (Fret (Rval v' free), K) Φ)
    ⊢ WPm (Fret (Rval v free), KFany_nan ty :: K) Φ.
  Proof.
    iIntros (Hv) "H". iApply mwp_pure; first done.
    { exists (Fret (Rval v free), K), v. by split_and!. }
    iIntros "!>" (c' (v' & (Hn & Hv') & ->)). by iApply "H".
  Qed.

  (** A NaN is not a pointer. *)
  Lemma float_result_has_type ty v v' :
    float_result v v' -> has_type_prop v' ty ->
    nonptr_prim_type ty || is_ptr_type ty ->
    has_type v ty ⊢ has_type v' ty.
  Proof.
    move=> [->|[ft [f [f' [-> [-> _]]]]]] Ht Hty; first done.
    move: Hty => /Is_true_true /orb_true_iff [Hnp|Hptr].
    { iIntros "_". iApply has_type_prop_has_type_noptr; first by apply Is_true_true. done. }
    iIntros "_". iExFalso. iPureIntro.
    move: Ht Hptr. rewrite has_type_prop_drop_qualifiers /is_ptr_type.
    case: (drop_qualifiers ty) => // t. by rewrite has_type_prop_pointer => -[].
  Qed.
End with_cpp.

(** ** Tactics *)

(** A silent step of the machine. *)
Ltac wp_tau := iApply mwp_tau; [reflexivity || done | iNext].
