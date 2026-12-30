(*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)

(** * Soundness of the rule for <<switch>>

The machine follows [wp_switch]: it evaluates the operand, destroys the
temporaries, and selects an entry of [wp_switch_block] that is enabled for
the value of the operand. The body runs from that entry, and [Break] becomes
[Normal] ([Kswitch]).

The rule covers the value that matches no <<case>> label: if the body has a
<<default>> label, the entry of that label has the condition
[default_from_cases]; if not, [wp_switch_block] adds the entry
[(default_from_cases _, nil)] at the end, and the empty block gives
[Kswitch Q Normal = Q Normal]. Thus, for each integer, at least one entry is
enabled ([switch_entry_exists]), and the machine always has a step. *)

Require Import skylabs.iris.extra.proofmode.proofmode.
Require Import skylabs.iris.extra.bi.errors.

Require Import skylabs.lang.cpp.syntax.goto_facts.
Require Import skylabs.lang.cpp.logic.
Require Import skylabs.lang.cpp.model.opsem.sound_base.
Require Import skylabs.lang.cpp.model.opsem.aux_sound.
Require Import skylabs.lang.cpp.model.opsem.stmt_sound.
(* For the module types of the parameters of the functor. *)
Require Import skylabs.lang.cpp.model.opsem.array_sound.
Require Import skylabs.lang.cpp.model.opsem.ref_sound.
Require Import skylabs.lang.cpp.model.opsem.call_sound.

Module Type stmt_switch_sound_F (Import Mem : OPSEM_MEM) (Import Env : OPSEM_ENV Mem)
    (Import Core : SOUND_CORE Mem Env)
    (Import stmt_sound : stmt_sound_F Mem Env Core).
Import Env.WPE Env.const Env.builtins Env.cptr Env.destroy Env.initializers Env.call Env.func Env.atomics Env.E Env.S Env.E__newdelete Env.E__bitfield.

#[local] Set Printing Coercions.
#[local] Open Scope free_scope.

(** ** The entries of a <<switch>> body *)

#[local] Instance wp_switch_branch_dec sb z : Decision (wp_switch_branch sb z).
Proof. destruct sb; simpl; apply _. Defined.

(** A value matches a <<case>> label, or [default_from_cases] holds. *)
Lemma default_from_cases_or (l : list SwitchBranch) z :
  (exists sb, sb ∈ l /\ wp_switch_branch sb z) \/ default_from_cases l z.
Proof.
  rewrite /default_from_cases.
  elim: l => [|sb l IH] /=; first by right.
  destruct (decide (wp_switch_branch sb z)) as [Hz|Hz].
  - left. exists sb. split; [set_solver|done].
  - destruct IH as [[sb' [Hin Hsb']]|Hd].
    + left. exists sb'. split; [set_solver|done].
    + by right.
Qed.

(** Each value that matches a top-level <<case>> label, or that satisfies
    the condition of the <<default>> entry [Ldef], has an enabled entry. *)
Lemma switch_block_entry Ldef ls cases z :
  wp_switch_block Ldef ls = Some cases ->
  (exists sb, sb ∈ get_cases ls /\ wp_switch_branch sb z) \/
  (exists d, Ldef = Some d /\ d z) ->
  exists x, x ∈ cases /\ x.1 z.
Proof.
  elim: ls Ldef cases => [|s ls IH] Ldef cases /=.
  - destruct Ldef as [d|]; move=> [<-] [[sb [Hin _]]|[d' [Hd Hz]]] //.
    + set_solver.
    + simplify_eq. exists (d', []). split; [set_solver|done].
    + set_solver.
  - have Hgen : forall cs,
        wp_switch_block Ldef ls = Some cs ->
        (exists sb, sb ∈ get_cases ls /\ wp_switch_branch sb z) \/
        (exists d, Ldef = Some d /\ d z) ->
        exists x, x ∈ cs /\ x.1 z.
    { move=> cs Hcs H. exact: IH Hcs H. }
    destruct s; simpl;
      try (repeat case_match; try done; move=> Hcs Hz; exact: Hgen Hcs Hz).
    + (* [Scase] *)
      destruct (wp_switch_block Ldef ls) as [cs|] eqn:Hcs; last done.
      move=> [<-].
      move=> [[sb [Hin Hsb]]|Hd].
      * apply elem_of_cons in Hin as [->|Hin].
        { exists (wp_switch_branch s, ls). split; [set_solver|done]. }
        have [x [Hx Hxz]] := Hgen cs eq_refl (or_introl (ex_intro _ sb (conj Hin Hsb))).
        exists x. split; [set_solver|done].
      * have [x [Hx Hxz]] := Hgen cs eq_refl (or_intror Hd).
        exists x. split; [set_solver|done].
    + (* [Sdefault] *)
      destruct Ldef as [d|] => //.
      destruct (wp_switch_block None ls) as [cs|] eqn:Hcs; last done.
      move=> [<-].
      move=> [[sb [Hin Hsb]]|[d' [[<-] Hd]]].
      * have [x [Hx Hxz]] := IH None cs Hcs (or_introl (ex_intro _ sb (conj Hin Hsb))).
        exists x. split; [set_solver|done].
      * exists (d, ls). split; [set_solver|done].
Qed.

(** For each integer, at least one entry of a <<switch>> body is enabled. *)
Lemma switch_entry_exists b cases z :
  wp_switch_block (Some (default_from_cases (get_cases b))) b = Some cases ->
  exists x, x ∈ cases /\ x.1 z.
Proof.
  move=> Hcs. apply: switch_block_entry; first exact: Hcs.
  destruct (default_from_cases_or (get_cases b) z) as [?|Hd]; first by left.
  right. by eexists.
Qed.

(** ** The jumps back to a label before the entry *)

Lemma no_case_supported s : no_case s = true -> is_unsupported s = false.
Proof. by induction s. Qed.

(** Without a <<case>> or <<default>>, no value enters the body. *)
Lemma switch_block_no_case b : forall Ldef cases x,
  no_case (Sseq b) = true -> wp_switch_block Ldef b = Some cases -> x ∈ cases -> x.2 = nil.
Proof.
  induction b as [|s b IH] => Ldef cases x.
  { destruct Ldef => _ /= -[<-].
    - by move=> /elem_of_cons [->|/elem_of_nil].
    - by move=> /elem_of_nil. }
  move=> /andb_prop [Hs Hb].
  have -> : wp_switch_block Ldef (s :: b) =
      (if (if is_decl s then no_case (Sseq b) else no_case s)
       then wp_switch_block Ldef b else None) by destruct s.
  case_match; last done. exact: IH.
Qed.

(** An entry of the body [b] is the end of [b] after a <<case>> or
    <<default>>. The statements before it have no declaration and no
    unsupported statement, so a jump into [b] can go past them. *)
Lemma switch_block_suffix Ldef b cases x :
  wp_switch_block Ldef b = Some cases -> x ∈ cases ->
  x.2 = nil \/
  x.2 ∈ switch_entries b /\
  forall l, is_label l (goto_exits (Sseq x.2)) = true ->
    is_label l (block_goto_targets b) = false -> is_label l (goto_exits (Sseq b)) = true.
Proof.
  elim: b Ldef cases => [|s b IH] Ldef cases.
  { move=> H1 H2. left. exact: switch_block_no_case H1 H2. }
  (* The statement [s] before the entry. *)
  have Hs : forall Ldef cs, goto_can_skip s = true ->
      wp_switch_block Ldef b = Some cs -> x ∈ cs ->
      (forall ss, ss ∈ switch_entries b -> ss ∈ switch_entries (s :: b)) ->
      x.2 = nil \/
      x.2 ∈ switch_entries (s :: b) /\
      forall l, is_label l (goto_exits (Sseq x.2)) = true ->
        is_label l (block_goto_targets (s :: b)) = false ->
        is_label l (goto_exits (Sseq (s :: b))) = true.
  { move=> D cs Hk Hcs Hx He. destruct (IH D cs Hcs Hx) as [?|[Hin Hl]]; first by left.
    right. split; first exact: He. move=> l Hxl.
    rewrite block_goto_targets_cons Hk is_label_app => /orb_false_elim [H1 H2].
    rewrite goto_exits_block_cons H1 (Hl l Hxl H2) /=. apply orb_true_r. }
  (* The entry of [s] itself. *)
  have Hhere : goto_targets s = nil -> b ∈ switch_entries (s :: b) ->
      b ∈ switch_entries (s :: b) /\
      forall l, is_label l (goto_exits (Sseq b)) = true ->
        is_label l (block_goto_targets (s :: b)) = false ->
        is_label l (goto_exits (Sseq (s :: b))) = true.
  { move=> H1 Hin. split; first done. move=> l Hl _.
    rewrite goto_exits_block_cons H1 Hl /=. apply orb_true_r. }
  have [[sb Es]|[Es|[Hw He]]] : (exists sb, s = Scase sb) \/ s = Sdefault \/
      wp_switch_block Ldef (s :: b) =
        (if (if is_decl s then no_case (Sseq b) else no_case s)
         then wp_switch_block Ldef b else None) /\
      switch_entries (s :: b) = switch_entries b.
  { destruct s; eauto. }
  - subst s. cbn [wp_switch_block]. destruct (wp_switch_block Ldef b) as [cs|] eqn:Hcs; last done.
    move=> [<-] /elem_of_cons [->|Hx].
    + right. apply Hhere => //. by left.
    + apply (Hs Ldef cs) => // ss. by right.
  - subst s. cbn [wp_switch_block]. destruct Ldef as [d|]; last done.
    destruct (wp_switch_block None b) as [cs|] eqn:Hcs; last done.
    move=> [<-] /elem_of_cons [->|Hx].
    + right. apply Hhere => //. by left.
    + apply (Hs None cs) => // ss. by right.
  - rewrite Hw. destruct (is_decl s) eqn:Hd.
    { destruct (no_case (Sseq b)) eqn:Hb; last done.
      move=> Hcs Hx. left. exact: switch_block_no_case Hb Hcs Hx. }
    destruct (no_case s) eqn:Hn; last done. move=> Hcs Hx.
    apply (Hs Ldef cases) => //; last by rewrite He.
    rewrite /goto_can_skip. move: Hd. rewrite /is_decl. destruct (stmt_decl s) => // _.
    by rewrite no_case_supported.
Qed.

(** A machine value represents at most one integer. *)
Lemma val_related_Vint_inj {σ : genv} ty z1 z2 w :
  val_related ty (Vint z1) w -> val_related ty (Vint z2) w -> z1 = z2.
Proof.
  move=> H1 H2. apply: (val_related_Vint ty). etrans; first exact: H1. by symmetry.
Qed.

Section with_cpp.
  Context {thread_info : biIndex} {Σ : gFunctors} {CL : cpp_logic thread_info Σ}.
  Context {σ : genv}.


  (** The statement of the axiom [ax] of BRiCk. *)
  #[local] Notation RULE ax :=
    ltac:(let T := type of (ax thread_info Σ CL σ) in exact T) (only parsing).

  (** [Kcase], for each outcome. *)
  Lemma Kcase_goto tu ρ b (Q : Kpred) l :
    Kcase tu ρ b Q (Goto l) =
    if is_label l (case_goto_targets b) then wp tu ρ (Sseq (Sgoto l :: b)) (Kswitch Q)
    else Q (Goto l).
  Proof. rewrite /Kcase. destruct (case_goto_targets b); rewrite /= //; by case_match. Qed.

  Lemma Kcase_other tu ρ b (Q : Kpred) rt :
    (if rt is Goto _ then False else True) -> Kcase tu ρ b Q rt = Q rt.
  Proof. rewrite /Kcase. by destruct (case_goto_targets b), rt. Qed.

  (** The end of the body [b] of a <<switch>> that runs from the entry [ss]
      ([Kcase] and [switch_frames]). *)
  Lemma case_accepts tu tu' ρ b ss (Q : Kpred) K Φ :
    sub_module tu tu' ->
    ss = nil \/
    ss ∈ switch_entries b /\
    (forall l, is_label l (goto_exits (Sseq ss)) = true ->
      is_label l (block_goto_targets b) = false -> is_label l (goto_exits (Sseq b)) = true) ->
    denoteModule tu' -∗ accepts (goto_in (goto_exits (Sseq b))) Q K Φ -∗
    accepts (goto_in (goto_exits (Sseq ss))) (Kswitch (Kcase tu ρ b Q))
      (switch_frames tu' ρ b K) Φ.
  Proof.
    iIntros (Hsub Hss) "#M HK". iApply switch_accepts.
    iIntros (rt [Hrt Hbr]) "H".
    have Hf : (if rt is Goto l then is_label l (block_goto_targets b) = false else True) ->
        (goto_in (goto_exits (Sseq b)) rt) /\ (Kcase tu ρ b Q rt = Q rt).
    { destruct rt as [| | | | | |l] => Hl; try by rewrite Kcase_other.
      rewrite Kcase_goto is_label_case_goto_targets Hl. split; last done.
      destruct Hss as [->|[_ Hss]]; first done. exact: Hss. }
    destruct (match rt with Goto l => is_label l (block_goto_targets b) | _ => false end) eqn:Hl;
      last first.
    { (* The outcome leaves the <<switch>>. *)
      destruct Hf as [Hrt' ->]; first by destruct rt.
      rewrite -/(block_goto_targets b).
      destruct (block_goto_targets b) as [|l0 ls]; first by iApply ("HK" with "[//] H").
      iApply mwp_tau.
      { destruct rt as [| | | | | |l]; try done. simpl in Hl |- *. by rewrite Hl. }
      iNext. iApply (switch_accepts with "[HK] [//]").
      { iApply (accepts_mono with "HK"). by move=> ? []. }
      by destruct rt. }
    (* A jump back to a label before the entry. *)
    destruct rt as [| | | | | |l]; try done.
    have Hc : is_label l (case_goto_targets b) = true.
    { rewrite is_label_case_goto_targets Hl /=. apply existsb_exists.
      destruct Hss as [->|[Hin _]]; first done. exists ss. split; last done.
      by apply list_elem_of_In. }
    rewrite Kcase_goto Hc -/(block_goto_targets b).
    destruct (block_goto_targets b) as [|l0 ls] eqn:Hb; first done.
    iApply mwp_tau; first by simpl in Hl |- *; rewrite Hl. iNext.
    iApply (wp_use_exits with "M H"); first done. iApply switch_accepts.
    iApply (accepts_mono with "HK"). move=> rt [Hrt' _]. move: Hrt'. destruct rt as [| | | | | |l'] => //.
    rewrite /goto_in goto_exits_goto //. by rewrite Hb.
  Qed.

  Lemma wp_switch : RULE (@S_rules.wp_switch).
  Proof.
    intros tu ρ init decl e b Q. rewrite wp_unseal.
    iIntros "H" (tu' Hsub) "#M". iIntros (K Φ) "HK".
    destruct (pre_stmt init decl) as [ss|] eqn:Hpre.
    { iApply mwp_tau; first by rewrite /= Hpre. iNext.
      iApply ("H" $! tu' with "[//] M").
      iIntros (rt Hrt) "Q". iApply ("HK" with "[%] Q"). exact: goto_in_switch Hpre Hrt. }
    destruct (wp_switch_block _ b) as [cases|] eqn:Hcs;
      last by iApply mwp_loop; rewrite /= Hpre Hcs.
    iApply mwp_tau; first by rewrite /= Hpre Hcs. iNext.
    rewrite wp_operand_unseal.
    iApply ("H" $! tu' with "[//] M"). iIntros (v free) "_ H". iIntros (w Hw).
    wp_tau. iApply (interp_sound with "M H"); first done.
    iIntros "H". iDestruct "H" as (z ->) "H".
    have [x0 [Hx0 Hz0]] := switch_entry_exists _ _ z Hcs.
    iApply mwp_pure; first reflexivity.
    { eexists. exists z, x0. done. }
    iIntros "!>" (c' (z' & x & Hz' & Hx & Hxz & ->)).
    have ? := val_related_Vint_inj _ _ _ _ Hz' Hw. subst z'.
    iDestruct (big_andL_elem_of with "H") as "H"; first exact: Hx.
    iSpecialize ("H" with "[//]").
    have [Hb _] := block_sound tu x.2 tu' Hsub.
    iApply (Hb with "M H").
    iApply (case_accepts with "M"); [done|exact: switch_block_suffix Hcs Hx|].
    iApply (accepts_mono with "HK") => rt Hrt. by destruct init, decl.
  Qed.
End with_cpp.

End stmt_switch_sound_F.
