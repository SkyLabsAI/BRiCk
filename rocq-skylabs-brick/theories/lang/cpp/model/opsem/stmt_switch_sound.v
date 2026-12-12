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

  Lemma wp_switch : RULE (@S_rules.wp_switch).
  Proof.
    intros tu ρ init decl e b Q. rewrite wp_unseal.
    iIntros "H" (tu' Hsub) "#M". iIntros (K Φ) "HK".
    destruct (pre_stmt init decl) as [ss|] eqn:Hpre.
    { iApply mwp_tau; first by rewrite /= Hpre. iNext.
      iApply ("H" $! tu' with "[//] M").
      iIntros (rt _) "Q". by iApply ("HK" with "[//] Q"). }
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
    iApply (block_sound with "M H"); first done.
    iIntros (rt _) "Q".
    destruct rt; wp_tau; by iApply ("HK" with "[//] Q").
  Qed.
End with_cpp.

End stmt_switch_sound_F.
