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
    (<https://eel.is/c++draft/basic.start.dynamic>): the initialization of
    variables in different translation units is unordered, and so is the
    initialization of variables from template instantiations. The symbol
    table does not record which translation unit defines a variable, or the
    definition order in a unit, so [wp_program] chooses the order
    demonically: the proof must hold for each permutation of the
    initializers ([wp_global_inits_any]). This includes the orders that
    the standard allows, so it is sound, but a program whose initializers
    depend on the definition order in one unit cannot be verified yet.

    A proof does not usually do a case split on the permutation. If each
    initializer keeps a common frame [F] and only adds its own resources
    ([init_sem_const]), then all orders give the same result
    ([wp_global_inits_any_sem_const], [wp_program_sem_const]). This is the
    "semantic constness" of <<auto>>'s <<semantic_const.v>>, applied to
    initializers.

    ** Assumptions and limits

    - All dynamic initialization completes before [entry] starts. GCC and
      Clang do this. The standard also allows an implementation to defer it
      ([basic.start.dynamic]/5), which [wp_program] does not model.
    - Static initialization (zero and constant initialization) is not done
      before dynamic initialization. A variable [x] is initialized by its own
      initializer, in the chosen order. An initializer that reads [x] before
      that point does not have ownership of [x], so the proof cannot continue.
      This is sound, because each order that the model considers includes
      the orders of a real implementation.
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
    - Trust assumption: [genv_tu σ] is the cpp2v output of one translation
      unit that is the whole program. cpp2v gives a different name to each
      entity of one unit, also to two static locals of a function with the
      same identifier (<<x>>, <<x'0>>). But names do not include their
      translation unit: if two units each define <<static int n;>>, then
      [genv_tu σ] has one [n] (one object, one initializer) where the real
      program has two. The same applies to the static locals of identical
      <<static>> functions in two units, and to their
      [static_initialized] tokens. Rocq cannot state this assumption,
      because a [translation_unit] does not record linkage.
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
    wp_global_inits_any (startup_initializers (genv_tu σ)) (wp_entry entry Q).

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
    iApply (wp_global_inits_any_frame with "[K] (W S)"). by iApply wp_entry_frame.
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
    iDestruct ("K" with "S") as "[F K]".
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

  (** [wp_program_sem_const] for a program that is closed: its startup
      initializers and its static locals are those of [tu]. *)
  Lemma wp_program_sem_const_closed tu entry F (R : GlobalInitializer -> mpred)
      (Q : ptr -> epred) :
    startup_initializers (genv_tu σ) ≡ₚ startup_initializers tu ->
    startup_static_locals (genv_tu σ) ≡ₚ startup_static_locals tu ->
    (forall g, g ∈ startup_initializers tu -> init_sem_const g F (R g)) ->
    (static_locals_uninit tu -∗
     F ∗ (F -∗ ([∗ list] g ∈ startup_initializers tu, R g) -∗ wp_entry entry Q))%I
    |-- wp_program entry Q.
  Proof.
    intros Hclosed Hlocals Hgs. rewrite -(wp_program_sem_const _ F R).
    { rewrite /static_locals_uninit (big_opL_permutation _ _ _ Hlocals).
      iIntros "K S". iDestruct ("K" with "S") as "[$ K]".
      rewrite (big_opL_permutation _ _ _ Hclosed). iExact "K". }
    intros g. rewrite Hclosed. apply Hgs.
  Qed.
End with_cpp.
