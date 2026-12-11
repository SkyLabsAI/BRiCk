(*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)
(** * Program startup ([basic.start])

    [wp_program entry Q] is the weakest precondition of a whole program: it
    initializes the variables with static storage duration and then calls the
    function [entry] (usually <<main()>>) with no arguments. [Q] receives the
    pointer to the result object of [entry], as for [wp_fptr].

    The program is the translation unit of the genv, [genv_tu σ]. It must
    be the whole program, so that the initializers of all its variables run
    (see the trust assumption below).

    Before the initializers run, the program gives
    [static_initialized nm uninitialized] for each function-local <<static>>
    variable [nm] ([static_locals_uninit]). The declaration statement of
    [nm] ([Dinit]) uses it on the first use.

    ** Order of initialization

    The order of dynamic initialization is only partially specified
    (<https://eel.is/c++draft/basic.start.dynamic>). A unit initializes its
    variables with ordered initialization in definition order. The
    initialization of variables in different translation units is
    unordered, and so is the initialization of inline variables and of
    template specializations. [wp_program] chooses the order demonically
    ([wp_global_inits_ordered]): the proof must hold for each permutation of
    the initializers that keeps the chains [(genv_tu σ).(init_order)]
    ([respects_chain]). cpp2v gives a chain for each unit: its variables with
    ordered initialization, in definition order ([Dinit_order]). A variable
    that is in no chain can be at each position, so this includes the orders
    that the standard allows.

    A proof does not usually do a case split on the permutation. If each
    initializer keeps a common frame [F] and only adds its own resources
    ([init_sem_const]), then all orders give the same result
    ([wp_global_inits_any_sem_const], [wp_program_sem_const]). This is the
    "semantic constness" of <<auto>>'s <<semantic_const.v>>, applied to
    initializers. If the initializers of a chain depend on each other, each
    one changes the state of its chain ([init_step]), and the chains
    interleave in each order ([wp_global_inits_ordered_chains],
    [wp_program_units_ordered]).

    ** Assumptions and limits

    - All dynamic initialization completes before [entry] starts. GCC and
      Clang do this. The standard also allows an implementation to defer it
      ([basic.start.dynamic]/5), which [wp_program] does not model.
    - Static initialization (zero and constant initialization) is not done
      before dynamic initialization. A variable [x] is initialized by its own
      initializer, in the chosen order, also if it is in a chain after a
      variable with dynamic initialization. An initializer that reads or
      writes [x] before that point does not have ownership of [x], so the
      proof cannot continue. Thus a verified initializer does not access [x]
      before the initializer of [x] runs in the model, and it cannot see
      that a real implementation initialized [x] earlier.
    - A variable without an initializer ([global_init.NoInit]) is
      zero-initialized with [Eimplicit_init]: this has rules for scalars and
      arrays only.
    - [global_init.Extern] variables are defined by a different program
      part (for example a library) and are not initialized here. Neither are
      [global_init.ImplicitInit] variables (template instantiations without
      an instantiated initializer): a program that uses one cannot be
      verified yet.
    - cpp2v prints a <<thread_local>> variable with an [Eunsupported]
      initializer, so a program that has one cannot be verified.
    - Trust assumption: program startup initializes the variables of each
      chain of [(genv_tu σ).(init_order)] in chain order. cpp2v prints the
      chain of a unit; its cram test <<init_order.t>> compares the chain with
      the order of a program that Clang compiles.
    - Trust assumption: [genv_tu σ] is the whole program, and each name
      denotes one entity of it. cpp2v gives a different name to each
      entity of one unit, also to two static locals of a function with the
      same identifier (<<x>>, <<x'0>>). But names do not include their
      translation unit: if two units each define <<static int n;>>, then
      [genv_tu σ] has one [n] (one object, one initializer) where the real
      program has two. The same applies to the static locals of identical
      <<static>> functions in two units, and to their
      [static_initialized] tokens. [program_units] in
      [logic/program_link.v] states this assumption for a list of units:
      [link_check] rejects a name with internal linkage in two units, and
      the closed-world premise says that the units are the whole program.
    - Function-local <<static>> variables: each one has one guard in the
      program, so [static_initialized nm uninitialized] is exclusive. A
      <<thread_local>> static local has one guard for each thread: cpp2v
      does not print it as [global_init.Delayed], so it gets no token (see
      above).
    - The initializers must not start threads.
    - [Q] holds when [entry] returns. The destructors of static objects and
      the functions registered with <<atexit>> are not modeled
      ([basic.start.term]): [wp_program] does not say that they are safe.
 *)
Require Import skylabs.iris.extra.proofmode.proofmode.
Require Import skylabs.iris.extra.bi.errors.
Require Import skylabs.lang.cpp.syntax.
Require Import skylabs.lang.cpp.semantics.
Require Import skylabs.lang.cpp.logic.pred.
Require Import skylabs.lang.cpp.logic.path_pred.
Require Import skylabs.lang.cpp.logic.wp.
Require Import skylabs.lang.cpp.logic.destroy.
Require Import skylabs.lang.cpp.logic.initializers.
Require Import skylabs.lang.cpp.logic.stmt.

#[local] Arguments ERROR {_ _} _%_bs.
#[local] Arguments UNSUPPORTED {_ _} _%_bs.

(** ** The startup work of a translation unit *)

(** [startup_initializer nm ov] is the initialization that program startup
    does for the symbol [nm ↦ ov]. *)
Definition startup_initializer (nm : obj_name) (ov : ObjValue) : option GlobalInitializer :=
  match ov with
  | Ovar ty (global_init.Init e) =>
      Some {| g_name := nm ; g_type := ty ; g_init := ExprInit e |}
  | Ovar ty global_init.NoInit =>
      Some {| g_name := nm ; g_type := ty ; g_init := ZeroInit |}
  | _ => None
  end.

(** [startup_initializers tu] lists the initializers that run before the
    entry point. The order of the list has no meaning (see [wp_program]). *)
Definition startup_initializers (tu : translation_unit) : list GlobalInitializer :=
  omap (fun '(nm, ov) => startup_initializer nm ov) (map_to_list tu.(symbols)).

(** ** Function-local static variables

    cpp2v prints a function-local <<static>> variable as
    [global_init.Delayed]: its declaration statement ([Dinit]) initializes
    it, not program startup. A <<thread_local>> static local is not
    [global_init.Delayed]: it has the initializer [Eunsupported], so
    [wp_program] cannot be proved for a program that has one. *)
Definition is_static_local (ov : ObjValue) : bool :=
  if ov is Ovar _ global_init.Delayed then true else false.

(** [startup_static_locals tu] lists the static locals of [tu]. Each name
    occurs one time, because the names are the keys of a map. *)
Definition startup_static_locals (tu : translation_unit) : list obj_name :=
  (filter (fun kv => is_static_local kv.2) (map_to_list tu.(symbols))).*1.

(** ** Chains of ordered initialization *)

(** [respects_chain c ns]: the names [ns], an order of initialization, keep
    the order of the chain [c]. A name of [c] that is not in [ns] (for
    example a variable that cpp2v dropped) does not constrain the order, and
    a name of [ns] that is not in [c] can be at each position. *)
Definition respects_chain (c : init_chain) (ns : list obj_name) : Prop :=
  filter (fun n => n ∈ c) ns `sublist_of` c.

Lemma list_filter_ext_elem {A} (P1 P2 : A -> Prop)
    `{!forall x, Decision (P1 x), !forall x, Decision (P2 x)} (l : list A) :
  (forall x, x ∈ l -> P1 x <-> P2 x) -> filter P1 l = filter P2 l.
Proof.
  elim: l => [|x l IH] Hl; first done.
  have Hx : P1 x <-> P2 x by apply: Hl; set_solver.
  rewrite !filter_cons IH; last by move=> y Hy; apply: Hl; set_solver.
  repeat case_decide; naive_solver.
Qed.

Lemma sublist_length_eq {A} (l1 l2 : list A) :
  l1 `sublist_of` l2 -> length l2 <= length l1 -> l1 = l2.
Proof.
  induction 1 as [|x l1 l2 _ IH|x l1 l2 Hs _] => /= Hlen; first done.
  - f_equal. apply: IH. lia.
  - have := sublist_length _ _ Hs. lia.
Qed.

(** If each name of [c] is in [ns], then [respects_chain c ns] gives the
    exact order of the names of [c] in [ns]. *)
Lemma respects_chain_filter c ns :
  respects_chain c ns -> NoDup c -> (forall n, n ∈ c -> n ∈ ns) ->
  filter (fun n => n ∈ c) ns = c.
Proof.
  rewrite /respects_chain => Hs Hnd Hc. apply: (sublist_length_eq _ _ Hs).
  apply: submseteq_length. apply: (NoDup_submseteq _ _ Hnd).
  move=> n Hn. apply list_elem_of_filter. split; [done|exact: Hc].
Qed.

Lemma NoDup_join_elem {A} (ls : list (list A)) l :
  NoDup (mjoin ls) -> l ∈ ls -> NoDup l.
Proof.
  elim: ls => [|l' ls IH]; first set_solver.
  rewrite join_cons NoDup_app => -[Hl' [_ Hls]] /elem_of_cons [->|Hin]; first done.
  exact: IH.
Qed.

Lemma NoDup_join_lookup {A} (ls : list (list A)) i j l1 l2 x :
  NoDup (mjoin ls) -> ls !! i = Some l1 -> ls !! j = Some l2 -> i <> j ->
  x ∈ l1 -> x ∉ l2.
Proof.
  elim: ls i j => [|l ls IH] i j Hnd Hi Hj Hne Hx Hx2; first by destruct i; simplify_eq/=.
  move: Hnd; rewrite join_cons NoDup_app => -[_ [Hdis Hls]].
  destruct i as [|i], j as [|j]; simplify_eq/=; try done.
  - apply: (Hdis x Hx). apply list_elem_of_join. exists l2.
    split; [done|exact: list_elem_of_lookup_2 Hj].
  - apply: (Hdis x Hx2). apply list_elem_of_join. exists l1.
    split; [done|exact: list_elem_of_lookup_2 Hi].
  - apply: (IH i j Hls Hi Hj _ Hx Hx2). lia.
Qed.

Lemma big_sepL2_same {PROP : bi} {A} (Φ : A -> A -> PROP) l :
  ([∗ list] x ∈ l, Φ x x) ⊢ [∗ list] x;y ∈ l;l, Φ x y.
Proof. elim: l => [|x l IH] /=; first done. iIntros "[$ H]". by iApply IH. Qed.

Section with_cpp.
  Context `{Σ : cpp_logic} {σ : genv}.

  (** [static_locals_uninit tu]: each static local of [tu] is not
      initialized yet. *)
  Definition static_locals_uninit (tu : translation_unit) : mpred :=
    [∗ list] nm ∈ startup_static_locals tu, static_initialized nm uninitialized.

  (** The region of a global initializer: no local variables, no <<this>>.
      The return type is not used. *)
  #[local] Notation ρ_global := (Remp None None Tvoid) (only parsing).

  (** [wp_global_init g Q] runs the initializer [g] on the object
      [_global g.(g_name)], destroys its temporaries
      (<https://eel.is/c++draft/class.temporary#4>), and continues with [Q]. *)
  Definition wp_global_init (g : GlobalInitializer) (Q : epred) : mpred :=
    let tu := genv_tu σ in
    let run e := wp_initialize tu ρ_global g.(g_type) (_global g.(g_name)) e
                   (fun free => interp tu free Q) in
    match g.(g_init) with
    | ExprInit e => run e
    | ZeroInit => run (Eimplicit_init g.(g_type))
    | FunctionInit _ => ERROR "wp_global_init: function-local static"
    end.

  (** [wp_global_inits gs Q] runs the initializers [gs] in list order. *)
  Fixpoint wp_global_inits (gs : list GlobalInitializer) (Q : epred) : mpred :=
    match gs with
    | [] => Q
    | g :: gs => wp_global_init g (wp_global_inits gs Q)
    end.

  (** [wp_global_inits_any gs Q] runs the initializers [gs] in an order that
      is chosen demonically. *)
  Definition wp_global_inits_any (gs : list GlobalInitializer) (Q : epred) : mpred :=
    ∀ order, [| order ≡ₚ gs |] -∗ wp_global_inits order Q.

  (** [wp_global_inits_ordered cs gs Q] runs the initializers [gs] in an
      order that keeps each chain of [cs] ([respects_chain]) and is otherwise
      chosen demonically. *)
  Definition wp_global_inits_ordered (cs : list init_chain)
      (gs : list GlobalInitializer) (Q : epred) : mpred :=
    ∀ order, [| order ≡ₚ gs |] -∗
      [| List.Forall (fun c => respects_chain c (g_name <$> order)) cs |] -∗
      wp_global_inits order Q.

  (** [wp_entry entry Q] calls the function [entry] with no arguments. *)
  Definition wp_entry (entry : obj_name) (Q : ptr -> epred) : mpred :=
    match (genv_tu σ).(symbols) !! entry with
    | Some (Ofunction f) =>
        if bool_decide (f.(f_params) = [] /\ f.(f_arity) = Ar_Definite) then
          wp_fptr (type_of_value (Ofunction f)) (_global entry) [] Q
        else UNSUPPORTED "wp_entry: entry point with parameters"
    | _ => ERROR "wp_entry: the entry point is not a function"
    end.

  (** [wp_program entry Q]: see the comment at the top of this file. *)
  Definition wp_program (entry : obj_name) (Q : ptr -> epred) : mpred :=
    static_locals_uninit (genv_tu σ) -∗
    wp_global_inits_ordered (genv_tu σ).(init_order)
      (startup_initializers (genv_tu σ)) (wp_entry entry Q).

  (** *** Frame rules *)

  Lemma wp_global_init_frame g (Q Q' : epred) :
    (Q -∗ Q') |-- (wp_global_init g Q -∗ wp_global_init g Q').
  Proof.
    rewrite /wp_global_init. iIntros "K".
    case: (g_init g) => [e||?]; try by iIntros "$".
    all: iApply wp_initialize_frame; [done|]; iIntros (free);
      iApply (interp_frame with "K").
  Qed.

  Lemma wp_global_inits_frame gs (Q Q' : epred) :
    (Q -∗ Q') |-- (wp_global_inits gs Q -∗ wp_global_inits gs Q').
  Proof.
    elim: gs => [|g gs IH] /=; first by iIntros "K".
    iIntros "K". iApply wp_global_init_frame. by iApply IH.
  Qed.

  Lemma wp_global_inits_any_frame gs (Q Q' : epred) :
    (Q -∗ Q') |-- (wp_global_inits_any gs Q -∗ wp_global_inits_any gs Q').
  Proof.
    rewrite /wp_global_inits_any. iIntros "K W" (order Hperm).
    iApply (wp_global_inits_frame with "K"). by iApply "W".
  Qed.

  Lemma wp_global_inits_ordered_frame cs gs (Q Q' : epred) :
    (Q -∗ Q') |-- (wp_global_inits_ordered cs gs Q -∗ wp_global_inits_ordered cs gs Q').
  Proof.
    rewrite /wp_global_inits_ordered. iIntros "K W" (order Hperm Hcs).
    iApply (wp_global_inits_frame with "K"). by iApply "W".
  Qed.

  (** A proof for each order is a proof for each order that keeps the
      chains. *)
  Lemma wp_global_inits_any_ordered cs gs (Q : epred) :
    wp_global_inits_any gs Q |-- wp_global_inits_ordered cs gs Q.
  Proof. iIntros "W" (order Hperm _). by iApply "W". Qed.

  Lemma wp_entry_frame entry (Q Q' : ptr -> epred) :
    (∀ p, Q p -∗ Q' p) |-- (wp_entry entry Q -∗ wp_entry entry Q').
  Proof.
    rewrite /wp_entry. iIntros "K".
    repeat case_match; try by iIntros "$".
    iApply (wp_fptr_frame with "K").
  Qed.

  Lemma wp_program_frame entry (Q Q' : ptr -> epred) :
    (∀ p, Q p -∗ Q' p) |-- (wp_program entry Q -∗ wp_program entry Q').
  Proof.
    rewrite /wp_program. iIntros "K W S".
    iApply (wp_global_inits_ordered_frame with "[K] (W S)"). by iApply wp_entry_frame.
  Qed.

  (** *** Order independence

      [init_sem_const g F R]: the initializer [g] keeps the frame [F] and
      produces [R]. [F] is common to all the initializers of a program, so
      it can describe state that each of them reads. *)
  Definition init_sem_const (g : GlobalInitializer) (F R : mpred) : Prop :=
    forall Q : epred, F |-- ((F -∗ R -∗ Q) -∗ wp_global_init g Q).

  Lemma wp_global_inits_sem_const gs F (R : GlobalInitializer -> mpred) (Q : epred) :
    (forall g, g ∈ gs -> init_sem_const g F (R g)) ->
    F |-- ((F -∗ ([∗ list] g ∈ gs, R g) -∗ Q) -∗ wp_global_inits gs Q).
  Proof.
    elim: gs => [|g gs IH] /= Hgs.
    { iIntros "F K". by iApply ("K" with "F"). }
    iIntros "F K".
    iApply (Hgs g with "F"); first by left.
    iIntros "F Rg".
    iApply (IH with "F").
    { intros g' ?. apply Hgs. by right. }
    iIntros "F Rgs". iApply ("K" with "F"). iFrame.
  Qed.

  (** If each initializer is semantically const, the order does not matter. *)
  Lemma wp_global_inits_any_sem_const gs F (R : GlobalInitializer -> mpred) (Q : epred) :
    (forall g, g ∈ gs -> init_sem_const g F (R g)) ->
    F |-- ((F -∗ ([∗ list] g ∈ gs, R g) -∗ Q) -∗ wp_global_inits_any gs Q).
  Proof.
    rewrite /wp_global_inits_any => Hgs.
    iIntros "F K" (order Hperm).
    iApply (wp_global_inits_sem_const with "F").
    { intros g Hg. apply Hgs. by rewrite -Hperm. }
    rewrite (big_opL_permutation _ _ _ Hperm). done.
  Qed.

  (** The usual way to verify a program: the initializers keep [F] and
      produce [R], and the entry point is verified from [F] and the
      resources of all the initializers. [F] can contain the tokens of the
      static locals. *)
  Lemma wp_program_sem_const entry F (R : GlobalInitializer -> mpred) (Q : ptr -> epred) :
    (forall g, g ∈ startup_initializers (genv_tu σ) -> init_sem_const g F (R g)) ->
    (static_locals_uninit (genv_tu σ) -∗
     F ∗ (F -∗ ([∗ list] g ∈ startup_initializers (genv_tu σ), R g) -∗ wp_entry entry Q))%I
    |-- wp_program entry Q.
  Proof.
    rewrite /wp_program => Hgs. iIntros "K S".
    iDestruct ("K" with "S") as "[F K]". iApply wp_global_inits_any_ordered.
    by iApply (wp_global_inits_any_sem_const with "F K").
  Qed.

  (** An initializer that needs no resources and produces [R] is
      semantically const for each frame. *)
  Lemma init_sem_const_intro g F R :
    (forall Q : epred, (R -∗ Q) |-- wp_global_init g Q) ->
    init_sem_const g F R.
  Proof.
    intros Hg Q. iIntros "F K". iApply Hg. iIntros "R". iApply ("K" with "F R").
  Qed.

  (** *** Ordered initialization

      [init_step g F P R]: the initializer [g] keeps the frame [F] and
      changes [P] into [R]. [init_sem_const g F R] is the case [P = emp]. *)
  Definition init_step (g : GlobalInitializer) (F P R : mpred) : Prop :=
    forall Q : epred, (F ∗ P)%I |-- ((F -∗ R -∗ Q) -∗ wp_global_init g Q).

  Section chains.
    (** The initializers [gs] run in an order that keeps the chains [cs].
        [S c rest] is the state of the chain [c] when the variables [rest]
        of [c] are not initialized yet: [S c c] before the first
        initializer of [c], and [S c []] after the last one. Each
        initializer of a chain changes the state of its chain
        ([init_step]). Each initializer of a variable that is in no chain of
        [cs] keeps [F] and produces [R g] ([init_sem_const]). Because each
        step changes only the state of its own chain, the chains can
        interleave in each order. *)
    Context (gs : list GlobalInitializer) (cs : list init_chain) (F : mpred)
      (S : init_chain -> list obj_name -> mpred) (R : GlobalInitializer -> mpred).
    Hypothesis Hcs : NoDup (mjoin cs).
    Hypothesis Hstep : forall c n rest g,
      c ∈ cs -> (n :: rest) `suffix_of` c -> g ∈ gs -> g.(g_name) = n ->
      init_step g F (S c (n :: rest)) (S c rest).
    Hypothesis Hunord : forall g,
      g ∈ gs -> g.(g_name) ∉ mjoin cs -> init_sem_const g F (R g).

    (** The induction on [order]: [rs] are the parts of the chains that are
        not initialized yet. *)
    Lemma wp_global_inits_chains order rs (Q : epred) :
      NoDup (g_name <$> order) -> (forall g, g ∈ order -> g ∈ gs) ->
      Forall2 suffix rs cs ->
      (forall i r, rs !! i = Some r -> filter (fun n => n ∈ r) (g_name <$> order) = r) ->
      (forall i r c n, rs !! i = Some r -> cs !! i = Some c ->
                       n ∈ g_name <$> order -> n ∈ c -> n ∈ r) ->
      (F ∗ [∗ list] c;r ∈ cs;rs, S c r)%I |--
        ((F -∗ ([∗ list] c ∈ cs, S c []) -∗
          ([∗ list] g ∈ filter (fun g => g.(g_name) ∉ mjoin cs) order, R g) -∗ Q) -∗
         wp_global_inits order Q).
    Proof using Hcs Hstep Hunord.
      elim: order rs Q => [|g order IH] rs Q Hnd Hgs Hsuf Hfil Hcov.
      { iIntros "[F S] K". cbn [wp_global_inits]. rewrite filter_nil big_sepL_nil.
        iApply ("K" with "F [S] []"); last done.
        iDestruct (big_sepL2_mono _ (fun _ c _ => S c []) with "S") as "S".
        { move=> k c r _ Hr. by move: (Hfil k r Hr) => /= <-. }
        by iDestruct (big_sepL2_const_sepL_l (fun _ c => S c []) with "S") as "[_ $]". }
      have [Hn Hnd'] : g.(g_name) ∉ g_name <$> order /\ NoDup (g_name <$> order).
      { by move: Hnd; rewrite fmap_cons NoDup_cons. }
      have Hg : g ∈ gs by apply: Hgs; set_solver.
      have {}Hgs : forall g', g' ∈ order -> g' ∈ gs by move=> g' ?; apply: Hgs; set_solver.
      have Hcov1 : forall i r c n, rs !! i = Some r -> cs !! i = Some c ->
                                   n ∈ g_name <$> order -> n ∈ c -> n ∈ r.
      { move=> i r c n Hri Hci Hn' Hnc. apply: (Hcov _ _ _ _ Hri Hci _ Hnc).
        rewrite fmap_cons. set_solver. }
      destruct (list_find (fun r => g.(g_name) ∈ r) rs) as [[i r]|] eqn:Hfind.
      - (* [g] is the next initializer of the chain [i]. *)
        move: Hfind => /list_find_Some [Hri [Hgr _]].
        have [c [Hci Hrc]] := Forall2_lookup_l _ _ _ _ _ Hsuf Hri.
        have Hc : c ∈ cs := list_elem_of_lookup_2 _ _ _ Hci.
        have [rest [? Hrest]] : exists rest, r = g.(g_name) :: rest /\
            filter (fun n => n ∈ r) (g_name <$> order) = rest.
        { eexists. split; last done.
          by rewrite -{1}(Hfil i r Hri) fmap_cons filter_cons_True. }
        subst r.
        have Hord : g.(g_name) ∈ mjoin cs.
        { apply list_elem_of_join. exists c. split; last done.
          exact: (elem_of_suffix _ _ _ Hgr Hrc). }
        have Hsuf' : Forall2 suffix (<[i:=rest]> rs) cs.
        { rewrite -(list_insert_id cs i c Hci). apply: (Forall2_insert _ _ _ _ _ _ Hsuf).
          exact: (suffix_cons_l _ _ _ Hrc). }
        have Hfil' : forall j r, <[i:=rest]> rs !! j = Some r ->
                                 filter (fun n => n ∈ r) (g_name <$> order) = r.
        { move=> j r. destruct (decide (i = j)) as [<-|Hij].
          - rewrite list_lookup_insert_eq; last exact: (lookup_lt_Some _ _ _ Hri).
            move=> [<-]. etrans; [|exact Hrest]. apply: list_filter_ext_elem.
            move=> n Hn'. rewrite elem_of_cons. split; first by right.
            by case=> // ?; subst n; contradiction.
          - rewrite list_lookup_insert_ne // => Hrj.
            have [c' [Hcj Hrc']] := Forall2_lookup_l _ _ _ _ _ Hsuf Hrj.
            move: (Hfil j r Hrj). rewrite fmap_cons filter_cons_False //.
            move=> Hin. apply: (NoDup_join_lookup cs i j c c' (g_name g) Hcs Hci Hcj Hij).
            + exact: (elem_of_suffix _ _ _ Hgr Hrc).
            + exact: (elem_of_suffix _ _ _ Hin Hrc'). }
        have Hcov' : forall j r c n, <[i:=rest]> rs !! j = Some r -> cs !! j = Some c ->
                                     n ∈ g_name <$> order -> n ∈ c -> n ∈ r.
        { move=> j r' c' n. destruct (decide (i = j)) as [<-|Hij].
          - rewrite list_lookup_insert_eq; last exact: (lookup_lt_Some _ _ _ Hri).
            move=> [<-] Hcj Hn' Hnc. rewrite Hci in Hcj. simplify_eq.
            move: (Hcov1 i _ _ n Hri Hci Hn' Hnc). rewrite elem_of_cons.
            by case=> // ?; subst n; contradiction.
          - rewrite list_lookup_insert_ne //. exact: Hcov1. }
        rewrite filter_cons_False; last by move=> /(_ Hord).
        iIntros "[F S] K". cbn [wp_global_inits].
        iDestruct (big_sepL2_insert_acc with "S") as "[Sr S]"; [exact Hci|exact Hri|].
        iApply (Hstep c (g_name g) rest g Hc Hrc Hg eq_refl with "[$F $Sr]").
        iIntros "F Sr". iSpecialize ("S" with "Sr"). rewrite list_insert_id //.
        by iApply (IH (<[i:=rest]> rs) Q Hnd' Hgs Hsuf' Hfil' Hcov' with "[$F $S]").
      - (* The variable of [g] is in no chain. *)
        move: Hfind => /list_find_None /Forall_forall Hnot.
        have Hun : g.(g_name) ∉ mjoin cs.
        { move=> /list_elem_of_join [c [Hgc Hc]].
          have [j Hcj] := list_elem_of_lookup_1 _ _ Hc.
          have [r Hrj] : is_Some (rs !! j).
          { apply: lookup_lt_is_Some_2. rewrite (Forall2_length _ _ _ Hsuf).
            exact: (lookup_lt_Some _ _ _ Hcj). }
          apply: (Hnot r); first exact: list_elem_of_lookup_2 Hrj.
          apply: (Hcov _ _ _ _ Hrj Hcj _ Hgc). rewrite fmap_cons. set_solver. }
        have Hfil' : forall j r, rs !! j = Some r ->
                                 filter (fun n => n ∈ r) (g_name <$> order) = r.
        { move=> j r Hrj. move: (Hfil j r Hrj). rewrite fmap_cons filter_cons_False //.
          apply: Hnot. exact: list_elem_of_lookup_2 Hrj. }
        rewrite filter_cons_True //.
        iIntros "[F S] K". cbn [wp_global_inits].
        iApply (Hunord g Hg Hun with "F"). iIntros "F Rg".
        iApply (IH rs Q Hnd' Hgs Hsuf Hfil' Hcov1 with "[$F $S]").
        iIntros "F Sf Rs". iApply ("K" with "F Sf"). rewrite big_sepL_cons. iFrame.
    Qed.

    (** The initializers [gs] run in an order that keeps the chains
        [chains]. The proof uses the chains [cs] of [chains]: it gives the
        first state of each chain of [cs] and gets the last one. *)
    Lemma wp_global_inits_ordered_chains chains (Q : epred) :
      NoDup (g_name <$> gs) ->
      (forall c, c ∈ cs -> c ∈ chains) ->
      (forall n, n ∈ mjoin cs -> n ∈ g_name <$> gs) ->
      (F ∗ [∗ list] c ∈ cs, S c c)%I |--
        ((F -∗ ([∗ list] c ∈ cs, S c []) -∗
          ([∗ list] g ∈ filter (fun g => g.(g_name) ∉ mjoin cs) gs, R g) -∗ Q) -∗
         wp_global_inits_ordered chains gs Q).
    Proof using Hcs Hstep Hunord.
      move=> Hgs Hchains Hnames. iIntros "[F S] K" (order Hperm Hresp).
      have Hnames' : g_name <$> order ≡ₚ g_name <$> gs by rewrite Hperm.
      have Hnd : NoDup (g_name <$> order) by rewrite Hnames'.
      have Hin : forall g, g ∈ order -> g ∈ gs by move=> g; rewrite Hperm.
      have Hfil : forall i c, cs !! i = Some c ->
                              filter (fun n => n ∈ c) (g_name <$> order) = c.
      { move=> i c Hci. have Hc := list_elem_of_lookup_2 _ _ _ Hci.
        apply: respects_chain_filter.
        - move: Hresp => /Forall_forall. apply. exact: Hchains.
        - exact: (NoDup_join_elem _ _ Hcs Hc).
        - move=> n Hn. rewrite Hnames'. apply: Hnames. apply list_elem_of_join.
          by exists c. }
      have Hcov : forall i r c n, cs !! i = Some r -> cs !! i = Some c ->
                                  n ∈ g_name <$> order -> n ∈ c -> n ∈ r.
      { move=> i r c n -> [<-] _. done. }
      have Hf : filter (fun g => g.(g_name) ∉ mjoin cs) order ≡ₚ
                filter (fun g => g.(g_name) ∉ mjoin cs) gs by rewrite Hperm.
      iApply (wp_global_inits_chains order cs Q Hnd Hin ltac:(reflexivity) Hfil Hcov
               with "[$F S]").
      { by iApply big_sepL2_same. }
      iIntros "F Sf Rs". iApply ("K" with "F Sf").
      by rewrite (big_opL_permutation _ _ _ Hf).
    Qed.
  End chains.

  (** *** From a part of the program to the program

      A client verifies a translation unit [tu] with [tu ⊧ σ]. These lemmas
      move its proofs to [genv_tu σ]. *)

  Lemma wp_global_init_expr tu nm ty e (Q : epred) :
    tu ⊧ σ ->
    wp_initialize tu ρ_global ty (_global nm) e (fun free => interp tu free Q)
    |-- wp_global_init {| g_name := nm ; g_type := ty ; g_init := ExprInit e |} Q.
  Proof.
    move=> /genv_compat_submodule Hsub. rewrite /wp_global_init/=.
    iApply wp_initialize_frame; [done|]. iIntros (free).
    iApply interp_frame_strong; [done|]. by iIntros "$".
  Qed.

  Lemma wp_global_init_zero tu nm ty (Q : epred) :
    tu ⊧ σ ->
    wp_initialize tu ρ_global ty (_global nm) (Eimplicit_init ty) (fun free => interp tu free Q)
    |-- wp_global_init {| g_name := nm ; g_type := ty ; g_init := ZeroInit |} Q.
  Proof.
    move=> /genv_compat_submodule Hsub. rewrite /wp_global_init/=.
    iApply wp_initialize_frame; [done|]. iIntros (free).
    iApply interp_frame_strong; [done|]. by iIntros "$".
  Qed.

  (** The entry point as [tu] declares it. *)
  Lemma wp_entry_intro tu entry f (Q : ptr -> epred) :
    tu ⊧ σ ->
    tu.(symbols) !! entry = Some (Ofunction f) ->
    f.(f_params) = [] -> f.(f_arity) = Ar_Definite ->
    wp_fptr (type_of_value (Ofunction f)) (_global entry) [] Q |-- wp_entry entry Q.
  Proof.
    move=> /genv_compat_submodule Hsub Hf Hp Ha.
    have [v' [Hv' Hle]] := syms_compat _ _ Hsub _ _ Hf.
    rewrite /wp_entry Hv'.
    destruct v' as [? ?|f'|?|?|?]; try by move: Hle; rewrite /ObjValue_ler/=.
    have Hty : type_of_value (Ofunction f) = type_of_value (Ofunction f').
    { case: (type_of_value_ObjValue_ler _ _ Hle) => [//|[? [? [Hinc _]]]].
      by move: Hinc; rewrite /type_of_value/=. }
    have [Hp' Ha'] : f'.(f_params) = [] /\ f'.(f_arity) = Ar_Definite.
    { move: Hle; rewrite /ObjValue_ler/=.
      repeat (case_bool_decide; [|done]).
      repeat case_match => //; repeat (case_bool_decide; [|done]); intros _;
        (split; [|congruence]); try congruence.
      all: match goal with
           | H : List.map _ _ = List.map _ _ |- _ =>
               rewrite Hp /= in H; symmetry in H; exact: (List.map_eq_nil _ _ H)
           end. }
    rewrite bool_decide_true; last done.
    by rewrite Hty.
  Qed.

End with_cpp.
