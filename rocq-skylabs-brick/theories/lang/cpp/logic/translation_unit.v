(*
 * Copyright (c) 2020 BlueRock Security, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)

(** this module provides a denotational/axiomatic semantics to c++ compilation
    units.
 *)
Require Import skylabs.prelude.base.
Require Import skylabs.lang.cpp.syntax.
Require Import skylabs.lang.cpp.semantics.
Require Import skylabs.lang.cpp.logic.pred.
Require Import skylabs.lang.cpp.logic.path_pred.
Require Import skylabs.lang.cpp.logic.heap_pred.
Require Import skylabs.iris.extra.proofmode.proofmode.

Import ChargeNotation.


Section with_cpp.
  Context `{Σ : cpp_logic} {σ : genv}.

  (** [init_validR ty] is what loading a program gives at the address of a
      variable of type [ty]: [reference_to ty], that is, validity (strict
      validity, except for zero-sized arrays) and alignment to [align_of ty]
      ([basic.align]).

      For an <<extern>> declaration this trusts the declaration: the program
      defines the variable with this type, so with this alignment, also when
      this unit cannot know the alignment (an incomplete or unsupported
      class). Link-time checks are to verify that the definitions fulfil the
      declarations; until they exist, findings that depend on a declaration
      that is fulfilled outside its unit are conditional (auto's
      <<tests/unsound/gate-rocq.md>>). *)
  Definition init_validR (ty : type) : Rep := reference_toR ty.
  #[global] Hint Opaque init_validR : sl_opacity.
  #[global] Instance init_validR_persistent : Persistent1 init_validR.
  Proof. intros; rewrite /init_validR; apply _. Qed.
  #[global] Instance init_validR_affine : Affine1 init_validR := _.

  Definition denoteSymbol (n : obj_name) (o : ObjValue) : mpred :=
    _global n |->
        match o with
        | Ovar t e => init_validR t
        | Ofunction f =>
          match f.(f_body) with
          | None => svalidR
          | Some body => as_Rep (code_at f)
          end
        | Omethod m =>
          match m.(m_body) with
          | None => svalidR
          | Some body => as_Rep (method_at m)
          end
        | Oconstructor c =>
          match c.(c_body) with
          | None => svalidR
          | Some body => as_Rep (ctor_at c)
          end
        | Odestructor d =>
          match d.(d_body) with
          | None => svalidR
          | Some body => as_Rep (dtor_at d)
          end
        end.
  #[global] Hint Opaque denoteSymbol : sl_opacity.

  #[global] Instance denoteSymbol_persistent {n o} : Persistent (denoteSymbol n o).
  Proof. rewrite /denoteSymbol; repeat case_match; apply _. Qed.

  #[global] Instance denoteSymbol_affine {n o} : Affine (denoteSymbol n o) := _.

  (** [is_strict_valid o] states that if the declaration [o] occurs in a
      translation unit, the pointer to it is guaranteed to be strictly valid.
   *)
  Definition is_strict_valid (o : ObjValue) : bool :=
    match o with
    | Ovar t _ => negb (zero_sized_array t)
    | _ => true
    end.

  Lemma denoteSymbol_strict_valid n o :
    is_strict_valid o ->
    denoteSymbol n o |-- strict_valid_ptr (_global n).
  Proof.
    rewrite /denoteSymbol/init_validR/is_strict_valid; destruct o.
    { rewrite _at_reference_toR reference_to_elim.
      case: (zero_sized_array t) => //= _. by iIntros "(_ & _ & _ & $)". }
    all: intros _; case_match; last by rewrite _at_svalidR.
    all: rewrite !_at_as_Rep; auto using
      code_at_strict_valid, method_at_strict_valid, ctor_at_strict_valid, dtor_at_strict_valid.
  Qed.

  Lemma denoteSymbol_valid n o :
    denoteSymbol n o |-- valid_ptr (_global n).
  Proof.
    destruct (is_strict_valid o) eqn:Hs.
    { by rewrite denoteSymbol_strict_valid ?Hs // strict_valid_valid. }
    move: Hs.
    rewrite -_at_validR /denoteSymbol /init_validR /is_strict_valid.
    destruct o => //= ?. rewrite _at_validR _at_reference_toR reference_to_elim.
    by iIntros "(_ & _ & $ & _)".
  Qed.

  (** The address of a variable satisfies [reference_to] at its type. *)
  Lemma denoteSymbol_var_reference_to n t e :
    denoteSymbol n (Ovar t e) |-- reference_to t (_global n).
  Proof. by rewrite /denoteSymbol /init_validR _at_reference_toR. Qed.

  (** TODO incomplete *)
  Definition initSymbol (n : obj_name) (o : ObjValue) : mpred :=
    _at (_global n)
        match o with
        | Ovar t (global_init.Init e) =>
          emp (*
      Exists Q : FreeTemps -> mpred,
      □ (_at (_eq a) (uninitR (resolve:=resolve) t 1) -*
         Forall ρ ti, wp_init (resolve:=resolve) ti ρ t (Vptr a) e Q) ** Q emp
*)
      (* ^^ todo(gmm): static initialization is not yet supported *)
        | Ovar t global_init.NoInit =>
          uninitR t 1$m
        | _ => emp
        end.

  Definition denoteModule_def (tu : translation_unit) : mpred :=
    ([∗list] sv ∈ map_to_list tu.(symbols), denoteSymbol sv.1 sv.2) **
    [| module_le tu σ.(genv_tu) |].
  Definition denoteModule_aux : seal (@denoteModule_def). Proof. by eexists. Qed.
  Definition denoteModule := denoteModule_aux.(unseal).
  Definition denoteModule_eq : @denoteModule = _ := denoteModule_aux.(seal_eq).

  #[global] Hint Opaque denoteModule : typeclass_instances.

  #[global] Instance denoteModule_persistent {module} : Persistent (denoteModule module).
  Proof.
    red. rewrite denoteModule_eq /denoteModule_def; intros.
    destruct module; simpl.
    iIntros "[#M #H]"; iFrame "#".
  Qed.

  #[global] Instance denoteModule_affine {module} : Affine (denoteModule module).
  Proof. refine _. Qed.

  Lemma denoteModule_denoteSymbol n m o :
    m.(symbols) !! n = Some o ->
    denoteModule m |-- denoteSymbol n o.
  Proof.
    rewrite denoteModule_eq/denoteModule_def.
    iIntros (Hlookup) "[M _]".
    move: (NM.map_to_list_elements _ _ _ Hlookup) => [l1][l2] ->.
    rewrite big_opL_app big_opL_cons.
    by iDestruct "M" as "[_ [M _]]".
  Qed.

  Lemma denoteModule_strict_valid n m :
    is_strict_valid <$> (m.(symbols) !! n) = Some true ->
    denoteModule m |-- strict_valid_ptr (_global n).
  Proof.
    case E: lookup => [s |//] /= [Hs].
    by rewrite denoteModule_denoteSymbol // denoteSymbol_strict_valid // Hs.
  Qed.

  Lemma denoteModule_valid n m :
    m.(symbols) !! n <> None ->
    denoteModule m |-- valid_ptr (_global n).
  Proof.
    intros; iIntros "M".
    destruct (symbols m !! n) eqn:?; try congruence.
    iDestruct (denoteModule_denoteSymbol with "M") as "M"; eauto.
    by iApply denoteSymbol_valid.
  Qed.

  #[global] Instance denoteModule_models_observe tu : Observe [| tu ⊧ σ |] (denoteModule tu).
  Proof.
    apply observe_intro_only_provable.
    rewrite denoteModule_eq/denoteModule_def.
    iIntros "[_ %]". iPureIntro. constructor.
    destruct (module_le_spec tu (genv_tu σ)); eauto.
    destruct H.
  Qed.

  (** Weakening a symbol to a [ObjValue_ler]-smaller one. *)
  Lemma denoteSymbol_weaken n o o' :
    ObjValue_ler o o' ->
    denoteSymbol n o' |-- denoteSymbol n o.
  Proof.
    intros Hle.
    destruct o as [t e|f|m|c|d], o' as [t' e'|f'|m'|c'|d']; try done.
    { move: Hle => /= /andb_prop [/var_type_le_inv [->|[? [? [-> [-> Hz]]]]] _]; first done.
      rewrite /denoteSymbol/init_validR !_at_reference_toR.
      iIntros "#R". iDestruct (reference_to_elim with "R") as "(%Ha & _ & #V & S)".
      rewrite Hz. iApply (reference_to_intro with "S").
      rewrite has_type_ptr'. iFrame "V". iPureIntro.
      move: Ha. by rewrite /aligned_ptr_ty align_of_incomplete_array align_of_array. }
    all: rewrite {2}/denoteSymbol; case_match eqn:Hb;
      [|by rewrite _at_svalidR; apply denoteSymbol_strict_valid].
    all: rewrite /denoteSymbol; case_match eqn:Hb';
      [|by move: Hle => /=; rewrite Hb Hb'; repeat case_match].
    all: rewrite !_at_as_Rep.
    - exact: code_at_mono.
    - exact: method_at_mono.
    - exact: ctor_at_mono.
    - exact: dtor_at_mono.
  Qed.

  (** [denoteModule] is monotone along [sub_module]: a client of [all] can
      use any [sub] that [all] refines. *)
  Lemma denoteModule_weaken all sub :
    sub_module sub all ->
    denoteModule all |-- denoteModule sub.
  Proof.
    intros Hsub.
    iIntros "#M".
    iDestruct (denoteModule_models_observe with "M") as %[Hall].
    rewrite {2}denoteModule_eq/denoteModule_def.
    iSplit; last first.
    { iPureIntro. destruct (module_le_spec sub (genv_tu σ)) as [|Hn]; first done.
      apply Hn. by etrans. }
    iApply big_sepL_intro. iIntros "!>" (k [n o] Hk) "/=".
    apply list_elem_of_lookup_2, NM.map_to_list_elements_inv in Hk.
    destruct (syms_compat _ _ Hsub n o Hk) as (o' & Hk' & Hle).
    iApply denoteSymbol_weaken; first exact: Hle.
    by iApply denoteModule_denoteSymbol.
  Qed.

End with_cpp.

Arguments denoteModule _ : simpl never.
