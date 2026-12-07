(*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)
(** * A program made of translation units

    [wp_program] (in [logic/program.v]) runs the startup work of
    [genv_tu σ], the whole program. A client verifies each translation unit
    [tu] with [tu ⊧ σ], which gives only part of [genv_tu σ]. This file
    connects the two: [program_units tus σ] says that the units [tus] link
    together ([link_check]) and make up the program [σ], and
    [wp_program_units] verifies [wp_program] from proofs about each unit.
 *)
Require Import skylabs.prelude.avl.
Require Import skylabs.iris.extra.proofmode.proofmode.
Require Import skylabs.lang.cpp.syntax.
Require Import skylabs.lang.cpp.semantics.
Require Export skylabs.lang.cpp.semantics.link_check.
Require Import skylabs.lang.cpp.logic.pred.
Require Import skylabs.lang.cpp.logic.wp.
Require Import skylabs.lang.cpp.logic.stmt.
Require Export skylabs.lang.cpp.logic.program.

(** ** Symbol tables with the same entries *)

Lemma NM_map_to_list_NoDup {A} (m : NM.t A) : NoDup (map_to_list m).*1.
Proof.
  rewrite /map_to_list/map_fold/NM.map_mapfold NM.fold_1 fold_left_cons app_nil_r.
  have -> : (rev (NM.elements m)).*1 ≡ₚ (NM.elements m).*1.
  { apply fmap_Permutation. symmetry. apply Permutation_rev. }
  have := NM.elements_3w m.
  elim=> [|[k v] l Hnin _ IH] /=; constructor; last done.
  move=> /list_elem_of_fmap [[k' v'] [/= Hk Hin]]. subst k'. apply: Hnin.
  apply SetoidList.InA_alt. exists (k, v'). split; last by apply list_elem_of_In.
  apply NM.Key.eq_refl.
Qed.

Lemma NM_map_to_list_perm {A} (m1 m2 : NM.t A) :
  (forall n, m1 !! n = m2 !! n) -> map_to_list m1 ≡ₚ map_to_list m2.
Proof.
  move=> Heq. apply NoDup_Permutation.
  1,2: exact: NoDup_fmap_1 (NM_map_to_list_NoDup _).
  move=> [k v]. split=> Hin; apply NM.map_to_list_elements_inv in Hin.
  - rewrite Heq in Hin.
    have [xs [ys ->]] := NM.map_to_list_elements _ _ _ Hin. set_solver.
  - rewrite -Heq in Hin.
    have [xs [ys ->]] := NM.map_to_list_elements _ _ _ Hin. set_solver.
Qed.

Lemma omap_perm {A B} (f : A -> option B) (l1 l2 : list A) :
  l1 ≡ₚ l2 -> omap f l1 ≡ₚ omap f l2.
Proof.
  induction 1 as [|x l1 l2 _ IH|x y l|l1 l2 l3 _ IH1 _ IH2]; [done|..].
  - simpl. case: (f x) => [?|]; [apply perm_skip|]; exact IH.
  - simpl. case: (f x) => [?|]; case: (f y) => [?|]; try done. apply perm_swap.
  - by rewrite IH1.
Qed.

Lemma startup_initializers_perm tu1 tu2 :
  (forall n, tu1.(symbols) !! n = tu2.(symbols) !! n) ->
  startup_initializers tu1 ≡ₚ startup_initializers tu2.
Proof. move=> /NM_map_to_list_perm H. exact: omap_perm. Qed.

Lemma startup_static_locals_perm tu1 tu2 :
  (forall n, tu1.(symbols) !! n = tu2.(symbols) !! n) ->
  startup_static_locals tu1 ≡ₚ startup_static_locals tu2.
Proof. move=> /NM_map_to_list_perm H. rewrite /startup_static_locals. by rewrite H. Qed.

(** Each startup initializer of the linked program is a startup initializer
    of one of its units. *)
Lemma startup_initializers_link tus g :
  g ∈ startup_initializers (link_program tus) ->
  exists tu, tu ∈ tus /\ g ∈ startup_initializers tu.
Proof.
  rewrite /startup_initializers => /list_elem_of_omap [[n o] [Hin Hg]].
  have Hn := NM.map_to_list_elements_inv _ _ _ Hin.
  have [tu [Htu Htn]] := program_symbols_lookup tus n o Hn.
  exists tu. split; first done.
  apply list_elem_of_omap. exists (n, o). split; last done.
  have [xs [ys ->]] := NM.map_to_list_elements _ _ _ Htn. set_solver.
Qed.

(** ** The names of the startup work

    The linked program has one entry for each name, also if more units
    define it (for example an <<inline>> variable). These lists give the
    names of the program from the names of each unit, without
    [link_program]: a client can compute the names of a unit in the file of
    that unit. *)

(** [startup_names tu]: the variables of [tu] that program startup
    initializes. *)
Definition startup_names (tu : translation_unit) : list obj_name :=
  g_name <$> startup_initializers tu.

(** [units_startup_names tus]: the variables of the units [tus] that
    program startup initializes, each one time. *)
Definition units_startup_names (tus : list translation_unit) : list obj_name :=
  remove_dups (tus ≫= startup_names).

(** [units_static_locals tus]: the static locals of the units [tus], each
    one time. *)
Definition units_static_locals (tus : list translation_unit) : list obj_name :=
  remove_dups (tus ≫= startup_static_locals).

Lemma startup_initializer_name n o g :
  startup_initializer n o = Some g -> g.(g_name) = n.
Proof. rewrite /startup_initializer. repeat case_match => //; by move=> [<-]. Qed.

(** A definition of a variable that program startup initializes is above
    only such definitions. *)
Lemma startup_initializer_le n o o' :
  ObjValue_ler o o' -> is_Some (startup_initializer n o) -> is_Some (startup_initializer n o').
Proof.
  rewrite /ObjValue_ler /ObjValue_le /startup_initializer => + [g Hg].
  repeat case_match; simplify_eq/=; by [|eexists].
Qed.

Lemma is_static_local_le o o' :
  ObjValue_ler o o' -> is_static_local o -> is_static_local o'.
Proof.
  rewrite /ObjValue_ler /ObjValue_le /is_static_local.
  repeat case_match; simplify_eq/=; by [].
Qed.

Lemma elem_of_startup_names tu n :
  n ∈ startup_names tu <->
  exists o, tu.(symbols) !! n = Some o /\ is_Some (startup_initializer n o).
Proof.
  rewrite /startup_names /startup_initializers. split.
  - move=> /list_elem_of_fmap [g [Hn /list_elem_of_omap [[n' o] [Hin Hg]]]].
    simpl in Hg. have -> : n = n' by rewrite Hn; exact: startup_initializer_name Hg.
    exists o.
    split; [exact: NM.map_to_list_elements_inv Hin|by eexists].
  - move=> [o [Hn [g Hg]]]. apply list_elem_of_fmap. exists g.
    split; first by symmetry; exact: startup_initializer_name Hg.
    apply list_elem_of_omap. exists (n, o). split; last done.
    have [xs [ys ->]] := NM.map_to_list_elements _ _ _ Hn. set_solver.
Qed.

Lemma elem_of_startup_static_locals tu n :
  n ∈ startup_static_locals tu <->
  exists o, tu.(symbols) !! n = Some o /\ is_static_local o.
Proof.
  rewrite /startup_static_locals. split.
  - move=> /list_elem_of_fmap [[n' o] [/= -> /list_elem_of_filter [/= Ho Hin]]].
    exists o. split; [exact: NM.map_to_list_elements_inv Hin|done].
  - move=> [o [Hn Ho]]. apply list_elem_of_fmap. exists (n, o). split; first done.
    apply list_elem_of_filter. split; first done.
    have [xs [ys ->]] := NM.map_to_list_elements _ _ _ Hn. set_solver.
Qed.

Lemma startup_names_NoDup tu : NoDup (startup_names tu).
Proof.
  rewrite /startup_names /startup_initializers.
  have := NM_map_to_list_NoDup tu.(symbols).
  elim: (map_to_list _) => [|[n o] l IH] /=; first by constructor.
  move=> /NoDup_cons [Hn /IH {}IH].
  destruct (startup_initializer n o) as [g|] eqn:Hg => //=.
  constructor; last done.
  move=> /list_elem_of_fmap [g' [Heq /list_elem_of_omap [[n' o'] [Hin Hg']]]].
  simpl in Hg'. apply: Hn. apply list_elem_of_fmap. exists (n', o'). split; last done.
  rewrite /= -(startup_initializer_name _ _ _ Hg) -(startup_initializer_name _ _ _ Hg').
  exact: Heq.
Qed.

Lemma startup_static_locals_NoDup tu : NoDup (startup_static_locals tu).
Proof.
  rewrite /startup_static_locals.
  have := NM_map_to_list_NoDup tu.(symbols).
  elim: (map_to_list _) => [|[n o] l IH] /=; first by constructor.
  move=> /NoDup_cons [Hn /IH {}IH]. rewrite filter_cons. case_decide => //=.
  constructor; last done.
  move=> /list_elem_of_fmap [[n' o'] [/= Heq /list_elem_of_filter [_ Hin]]].
  apply: Hn. apply list_elem_of_fmap. exists (n', o'). by split.
Qed.

Section link_check_nil.
  Context (tus : list translation_unit) (Hok : link_check tus = []).

  Lemma link_startup_names :
    startup_names (link_program tus) ≡ₚ units_startup_names tus.
  Proof using Hok.
    apply NoDup_Permutation; [apply startup_names_NoDup|apply NoDup_remove_dups|].
    move=> n. rewrite elem_of_remove_dups list_elem_of_bind elem_of_startup_names. split.
    - move=> [o [Hn Ho]]. have [tu [Htu Htn]] := program_symbols_lookup tus n o Hn.
      exists tu. split; last done. apply elem_of_startup_names. by exists o.
    - move=> [tu [/elem_of_startup_names [o [Htn Ho]] Htu]].
      have [o' [Hp Hle]] := link_check_symbols tus Hok tu n o Htu Htn.
      exists o'. split; [done|exact: startup_initializer_le Hle Ho].
  Qed.

  Lemma link_static_locals :
    startup_static_locals (link_program tus) ≡ₚ units_static_locals tus.
  Proof using Hok.
    apply NoDup_Permutation; [apply startup_static_locals_NoDup|apply NoDup_remove_dups|].
    move=> n. rewrite elem_of_remove_dups list_elem_of_bind elem_of_startup_static_locals. split.
    - move=> [o [Hn Ho]]. have [tu [Htu Htn]] := program_symbols_lookup tus n o Hn.
      exists tu. split; last done. apply elem_of_startup_static_locals. by exists o.
    - move=> [tu [/elem_of_startup_static_locals [o [Htn Ho]] Htu]].
      have [o' [Hp Hle]] := link_check_symbols tus Hok tu n o Htu Htn.
      exists o'. split; [done|exact: is_static_local_le Hle Ho].
  Qed.
End link_check_nil.

(** ** The units of a program *)

(** [program_units tus σ]: the translation units [tus] make up the program
    [σ].
    - They link together: [link_check] reports no error. In particular, no
      two units have a symbol with internal linkage of the same name
      ([Linternal_shared]).
    - [σ] has the types and the ABI of the units.
    - Closed world: the symbols of [σ] are the symbols of the linked units,
      and no others. Rocq cannot check this premise: it is the trust
      assumption that [tus] are all the parts of the program. *)
Record program_units (tus : list translation_unit) (σ : genv) : Prop := {
  program_units_link_check : link_check tus = [];
  program_units_compat : (link_program tus) ⊧ σ;
  program_units_closed : forall n,
    (genv_tu σ).(symbols) !! n = (link_program tus).(symbols) !! n;
}.

(** A client verifies each unit with [tu ⊧ σ]. *)
Lemma program_units_unit tus σ tu :
  program_units tus σ -> tu ∈ tus -> tu ⊧ σ.
Proof.
  case=> Hok Hc _ Htu. constructor.
  etrans; [exact: link_check_sub_module Hok tu Htu|exact: genv_compat_submodule].
Qed.

Section with_cpp.
  Context `{Σ : cpp_logic} {σ : genv}.

  (** [wp_program] for a program made of the units [tus].
      - Each unit proves that its own initializers keep [F] and produce
        [R n] for the variable [n].
      - The entry point is verified from [F], and from [R n] for each
        variable [n] of the program. A variable that more units define
        (for example an <<inline>> variable) gives one [R n].
      The lists [units_static_locals tus] and [units_startup_names tus]
      come from the units; [link_program] is not computed. *)
  Lemma wp_program_units tus entry F (R : obj_name -> mpred) (Q : ptr -> epred) :
    program_units tus σ ->
    (forall tu g, tu ∈ tus -> g ∈ startup_initializers tu ->
                  init_sem_const g F (R g.(g_name))) ->
    (([∗ list] n ∈ units_static_locals tus, static_initialized n uninitialized) -∗
     F ∗ (F -∗ ([∗ list] n ∈ units_startup_names tus, R n) -∗ wp_entry entry Q))%I
    |-- wp_program entry Q.
  Proof.
    move=> [Hok _ Hclosed] Hgs.
    have Hinit := startup_initializers_perm _ _ Hclosed.
    have Hlocals : startup_static_locals (genv_tu σ) ≡ₚ units_static_locals tus.
    { etrans; [exact: startup_static_locals_perm Hclosed|exact: link_static_locals]. }
    have Hnames : g_name <$> startup_initializers (genv_tu σ) ≡ₚ units_startup_names tus.
    { etrans; [exact: fmap_Permutation Hinit|exact: link_startup_names]. }
    rewrite -(wp_program_sem_const _ F (fun g => R g.(g_name))).
    { rewrite /static_locals_uninit (big_opL_permutation _ _ _ Hlocals).
      iIntros "K S". iDestruct ("K" with "S") as "[$ K]". iIntros "F Rs".
      iApply ("K" with "F").
      rewrite -(big_opL_permutation _ _ _ Hnames) big_sepL_fmap. iExact "Rs". }
    move=> g. rewrite Hinit => /startup_initializers_link [tu [Htu Hg]].
    exact: Hgs Htu Hg.
  Qed.
End with_cpp.
