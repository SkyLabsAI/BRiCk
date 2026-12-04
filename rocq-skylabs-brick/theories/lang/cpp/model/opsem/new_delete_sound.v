(*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)

(** * Soundness of the rules for new-expressions and delete-expressions

Each soundness lemma [X] of this file has the statement of the axiom [X] of
[logic/new_delete.v] ([RULE]). The machine supports the objects of scalar
type ([scalar_type]):

- [new T(e)], [new T] and the placement form [new (p) T(e)]: the call of the
  allocation function ([plan_new]), then the creation of the object in the
  storage ([Anew], [mem_interp_new_obj]) and its initialization ([KFnew]).

The machine loops on the other forms (arrays, classes, a null result of the
allocation function, delete-expressions). *)

Require Import skylabs.iris.extra.proofmode.proofmode.
Require Import skylabs.iris.extra.bi.errors.

Require Import skylabs.lang.cpp.logic.
Require Import skylabs.lang.cpp.model.opsem.sound_base.
Require Import skylabs.lang.cpp.model.opsem.aux_sound.
Require Import skylabs.lang.cpp.model.opsem.call_sound.
(* For the module types of the parameters of the functor. *)
Require Import skylabs.lang.cpp.model.opsem.array_sound.
Require Import skylabs.lang.cpp.model.opsem.ref_sound.

Module Type new_delete_sound_F (Import Mem : OPSEM_MEM) (Import Env : OPSEM_ENV Mem)
    (Import Core : SOUND_CORE Mem Env).
Import Env.WPE Env.const Env.builtins Env.cptr Env.destroy Env.initializers Env.call Env.func Env.atomics Env.E Env.S Env.E__newdelete Env.E__bitfield.

#[local] Set Printing Coercions.

(** ** Facts about types *)

Lemma scalar_type_erase_eq ty rty c : scalar_type ty = Some (rty, c) -> rty = erase_qualifiers ty.
Proof.
  rewrite /scalar_type (erase_qualifiers_decompose_type ty).
  destruct (decompose_type ty) as [cv t]; simpl.
  destruct (q_volatile cv) => //. by destruct t => //= -[<- _].
Qed.

(** The alignment that a new-expression requires of the storage
    ([new_storage_alignment]) is a multiple of the alignment of the type. *)
Lemma new_storage_alignment_divide {σ : genv} tu nm aty al :
  align_of aty = Some al -> (al | new_storage_alignment tu nm al)%N.
Proof.
  move=> Hal. destruct (requires_default_alignment tu nm && _) eqn:Hc; last done.
  move/andb_prop: Hc => [_ Hle]. apply N.leb_le in Hle.
  destruct (align_of_power_of_two _ _ Hal) as [n ->].
  rewrite /STDCPP_DEFAULT_NEW_ALIGNMENT in Hle |- *.
  have Hn : (n <= 4)%N.
  { apply (N.pow_le_mono_r_iff 2); first lia. by rewrite -[(2 ^ 4)%N]/16%N. }
  exists (2 ^ (4 - n))%N. rewrite -N.pow_add_r N.sub_add //.
Qed.

Section with_cpp.
  Context {thread_info : biIndex} {Σ : gFunctors} {CL : cpp_logic thread_info Σ}.
  Context {σ : genv} {MM : MachineMem} {SI : StateInterp σ}.

  (** ** Lifting lemmas *)

  (** The creation of a new object ([Anew], [mem_interp_new_obj]). *)
  Lemma mwp_new c aty ty cv ps k sz al Φ :
    plan σ c = Anew aty ps k ->
    scalar_type aty = Some (ty, cv) -> size_of σ aty = Some sz -> align_of aty = Some al ->
    _at ps (blockR sz (cQp.mut 1)) -∗ _at ps (alignedR al) -∗
    ▷ (∀ pobj, provides_storage ps pobj aty -∗ pobj |-> tptstoR ty (cQp.mut 1) Vundef -∗
         _at pobj (new_token.R 1 (new_token.mk aty ps 0)) -∗ WPm (k pobj) Φ) -∗
    WPm c Φ.
  Proof.
    iIntros (Hp Hs Hsz Hal) "B A H". iLöb as "IH". iApply mwp_lift; first by rewrite Hp.
    iIntros (m) "Hm". iApply fupd_mask_intro; first set_solver. iIntros "Hclose".
    iSplit. { iPureIntro. exists c, m. rewrite /mstep Hp /=. by right. }
    iIntros "!>" (c1 m'). rewrite /mstep Hp /=.
    iIntros ([[pobj [Ha ->]]|[-> ->]]); iMod "Hclose" as "_".
    - iMod (mem_interp_new_obj with "Hm B A") as "($ & PS & T & N)"; [done..|].
      iModIntro. by iApply ("H" with "PS T N").
    - iModIntro. iFrame "Hm". by iApply ("IH" with "B A H").
  Qed.
End with_cpp.

Section with_cpp.
  Context {thread_info : biIndex} {Σ : gFunctors} {CL : cpp_logic thread_info Σ}.
  Context {σ : genv}.


  (** The statement of the axiom [ax] of BRiCk. *)
  #[local] Notation RULE ax :=
    ltac:(let T := type of (ax thread_info Σ CL σ) in exact T) (only parsing).

  (** ** The receive steps *)

  (** The receive step of a pointer result ([operand_receive]). The
      postcondition gives the pointer; the lemma does not need [has_type]. *)
  Lemma recv_ptr_sound (r : ptr) (free : FreeTemps.t) (R : ptr -> epred) K Φ :
    operand_receive (Tptr Tvoid) r (fun v => Exists p, [| v = Vptr p |] ** R p) -∗
    (∀ p, R p -∗ WPm (Fret (Rval (Vptr p) free), K) Φ) -∗
    WPm (Fret (Robj r), KFrecv VCo (Tptr Tvoid) free :: K) Φ.
  Proof.
    iIntros "R HK". rewrite operand_receive.unlock /=.
    iDestruct "R" as (v) "[R Q]". iDestruct "Q" as (p) "[-> Q]".
    rewrite _at_tptsto_fuzzyR. iDestruct "R" as (v' Hv) "R".
    iApply (mwp_load _ _ _ _ (Vptr p)); first done.
    iSplit.
    - iExists _, v'. by iFrame.
    - iIntros "!>" (w Hw). rewrite (call_val_related_ptr _ _ _ Hw).
      iApply (mwp_free with "R"); first done.
      iIntros "!>". by iApply "HK".
  Qed.

  (** ** New-expressions *)

  (** After the call of the allocation function: the creation of the object
      in the storage at [ps] ([KFnew], [Anew]), then its initialization
      ([wp_opt_initialize]) and the result ([KFnew_ret]). *)
  Lemma new_tail_sound tu tu' ρ aty oinit ps free (Q : val -> FreeTemps.t -> epred)
      ty c sz al K Φ :
    sub_module tu tu' -> scalar_type aty = Some (ty, c) ->
    size_of σ aty = Some sz -> align_of aty = Some al ->
    (if oinit is None then c else false) = false -> ps <> nullptr ->
    denoteModule tu' -∗
    _at ps (blockR sz (cQp.mut 1)) -∗ _at ps (alignedR al) -∗
    (Forall pobj : ptr, provides_storage ps pobj aty -*
       wp_opt_initialize ρ tu oinit aty pobj (fun free' =>
         pobj |-> new_token.R 1 (new_token.mk aty ps 0) -* Q (Vptr pobj) (free' >*> free)%free)) -∗
    (∀ v free, has_type v (Tptr aty) -∗ Q v free -∗
       ∀ w, [| val_related (Tptr aty) v w |] -∗ WPm (Fret (Rval w free), K) Φ) -∗
    WPm (Fret (Rval (Vptr ps) free), KFnew tu' ρ aty oinit :: K) Φ.
  Proof.
    iIntros (Hsub Hs Hsz Hal Hc Hnull) "#M B A H HK".
    iApply (mwp_new with "B A"); [by rewrite /= bool_decide_false|done..|].
    iIntros "!>" (pobj) "#PS T N". iSpecialize ("H" with "PS").
    iDestruct (observe (type_ptr ty pobj) with "T") as "#TP".
    iAssert (has_type (Vptr pobj) (Tptr aty)) as "#HT".
    { rewrite has_type_ptr'. iSplit; first by iApply type_ptr_valid.
      iDestruct (type_ptr_aligned_pure with "TP") as %Ha. iPureIntro.
      apply aligned_ptr_ty_erase_qualifiers. by rewrite -(scalar_type_erase_eq _ _ _ Hs). }
    destruct oinit as [init|]; simpl.
    - iApply (initialize_sound with "M H [T]"); first done.
      { iIntros (ty' c' Hs'). rewrite Hs in Hs'. by case: Hs' => <- _. }
      iIntros (free') "Q". wp_tau.
      iApply ("HK" with "HT [Q N]"); first by iApply "Q".
      done.
    - subst c. iMod (default_initialize_sound with "H T") as "Q"; first done.
      wp_tau. iApply ("HK" with "HT [Q N]"); first by iApply "Q".
      done.
  Qed.

  (** The call of the allocation function [new_fn] with the arguments [es]
      ([wp_args] in the order [nd], [wp_fptr], [interp]): the common part
      of [wp_operand_new] and [wp_operand_non_allocating_new]. The machine
      evaluates the arguments ([Fargs]), calls the function, and destroys
      the arguments ([KFcall_ret]); the stack then receives the result
      object. *)
  Lemma new_call_sound tu tu' ρ new_fn (es : list Expr) ts aty oinit
      (Pk : list ptr -> list ptr -> FreeTemps.t -> FreeTemps.t -> mpred)
      (R : FreeTemps.t -> ptr -> mpred) K Φ :
    sub_module tu tu' -> es <> nil ->
    as_function (normalize_type new_fn.2) = Some ts ->
    ts.(ft_arity) = Ar_Definite ->
    length ts.(ft_params) = length es -> forallb (param_ok_in tu') ts.(ft_params) = true ->
    denoteModule tu' -∗
    wp_args tu ρ evaluation_order.nd [] (args_for ts) es Pk -∗
    (∀ x vs ifree free, Pk x vs ifree free -∗
      |> wp_fptr (normalize_type new_fn.2) (_global new_fn.1) vs (fun res =>
           interp tu ifree (R free res))) -∗
    (∀ acc r, R (acc_free acc 1) r -∗
       WPm (Fret (Robj r), KFrecv VCo (Tptr Tvoid) (acc_free acc 1) :: KFnew tu' ρ aty oinit :: K) Φ) -∗
    WPm (Fargs evaluation_order.nd tu' ρ
           (map (fun '(t, e) => CIarg t e) (combine ts.(ft_params) es)) nil
           (CallGFin VCo (normalize_type new_fn.2) (_global new_fn.1) (Tptr Tvoid) ts.(ft_params)),
         KFnew tu' ρ aty oinit :: K) Φ.
  Proof.
    iIntros (Hsub Hne Haf Har Hlen Hsc) "#M H W HK".
    rewrite /args_for Har wp_args_definite //.
    iApply (eval_items_sound with "M H"); [done|done| | |].
    { destruct (ft_params ts) as [|t0 ts0]; last by destruct es.
      by destruct es. }
    { rewrite /= map_map. by apply map_ext => -[t e]. }
    (* The machine passes the argument objects: [pass_copies] without a copy. *)
    { iIntros (acc) "H". iDestruct (pass_copies_elim with "H") as "H". iDestruct ("W" with "H") as "H".
      iApply mwp_tau; first done. iNext.
      rewrite wp_fptr_unseal. iApply (wp_fptr_m_elim with "H").
      iIntros (r) "H". wp_tau.
      rewrite (early_destroy_scalar _ tu') //.
      iApply (interp_sound with "M H"); first done.
      iIntros "Q". wp_tau. by iApply "HK". }
  Qed.

  Lemma wp_operand_new : RULE (@E__newdelete.wp_operand_new).
  Proof.
    intros ρ tu oinit new_fn pa new_args aty Q targs nfty Htargs sz al Hsz Hal.
    rewrite wp_operand_unseal. iIntros "H" (tu' Hsub) "#M". iIntros (K Φ) "HK".
    set es := new_implicits tu.(abi) pa sz al ++ new_args.
    have Hp : plan σ (Feval VCo tu' ρ (Enew new_fn new_args (new_form.Allocating pa) aty None oinit), K) =
              plan_new σ tu' ρ new_fn new_args pa aty oinit K by reflexivity.
    rewrite /plan_new Hsz Hal -(abi_compat _ _ Hsub) in Hp.
    destruct (scalar_type aty) as [[ty c]|] eqn:Hs; last by iApply mwp_loop.
    destruct (if oinit is None then c else false) eqn:Hc; first by iApply mwp_loop.
    rewrite -/nfty in Hp.
    destruct (as_function nfty) as [ft|] eqn:Haf; last by iApply mwp_loop.
    case: Htargs => <-.
    destruct (ft_arity ft) eqn:Har; last by iApply mwp_loop.
    destruct (bool_decide _ && _) eqn:Hg; last by iApply mwp_loop.
    move: Hg => /andb_prop [/bool_decide_eq_true Hlen Hsc].
    iApply mwp_tau; first exact: Hp. iNext.
    iApply (new_call_sound with "M H [] [HK]"); [done|by rewrite /es; destruct pa|done|done|done|done| |].
    { iIntros (x vs ifree free) "H". iExact "H". }
    iIntros (acc r) "H".
    iApply (recv_ptr_sound with "H"). iIntros (ps) "H".
    case_bool_decide as Hnull.
    { iApply mwp_loop. by rewrite /= bool_decide_true. }
    iDestruct "H" as "(A & B & H)".
    iApply (new_tail_sound with "M B [A] H HK"); [done|done|done|done|done|done|].
    by rewrite -(alignedR_divide_weaken _ al (new_storage_alignment_divide tu new_fn.1 aty al Hal)).
  Qed.

  Lemma wp_operand_non_allocating_new : RULE (@E__newdelete.wp_operand_non_allocating_new).
  Proof.
    intros ρ tu oinit new_fn storage_expr aty Q nfty Hargs.
    rewrite wp_operand_unseal. iIntros "H" (tu' Hsub) "#M". iIntros (K Φ) "HK".
    iDestruct "H" as (sz al Hsz Hal) "H".
    have Hp : plan σ (Feval VCo tu' ρ (Enew new_fn [storage_expr] new_form.NonAllocating aty None oinit), K) =
              plan_new σ tu' ρ new_fn [storage_expr] false aty oinit K by reflexivity.
    rewrite /plan_new Hsz Hal -(abi_compat _ _ Hsub) in Hp.
    destruct (scalar_type aty) as [[ty c]|] eqn:Hs; last by iApply mwp_loop.
    destruct (if oinit is None then c else false) eqn:Hc; first by iApply mwp_loop.
    rewrite -/nfty in Hp.
    destruct (as_function nfty) as [ft|] eqn:Haf; last by iApply mwp_loop.
    have Hft : args_for ft = ([abi.size_t_type tu.(abi); Tptr Tvoid], Ar_Definite) by apply (inj Some).
    have Har : ft_arity ft = Ar_Definite by exact: (f_equal snd Hft).
    rewrite Har in Hp.
    destruct (bool_decide _ && _) eqn:Hg; last by iApply mwp_loop.
    move: Hg => /andb_prop [/bool_decide_eq_true Hlen Hsc].
    rewrite -Hft.
    iApply mwp_tau; first exact: Hp. iNext.
    iApply (new_call_sound _ _ _ _ [Eint sz (abi.size_t_type tu.(abi)); storage_expr] _ _ _ _
              (fun free res => Exists storage_ptr : ptr,
                 res |-> primR (Tptr Tvoid) 1$m (Vptr storage_ptr) **
                 [| storage_ptr <> nullptr |] **
                 storage_ptr |-> blockR sz 1$m **
                 storage_ptr |-> alignedR al **
                 (Forall (obj_ptr : ptr),
                    provides_storage storage_ptr obj_ptr aty -*
                    wp_opt_initialize ρ tu oinit aty obj_ptr (fun free' =>
                      obj_ptr |-> new_token.R 1 (new_token.mk aty storage_ptr 0) -*
                      Q (Vptr obj_ptr) (free' >*> free)%free)))%I
              with "M H [] [HK]"); [done|done|done|done|done|done| |].
    { iIntros (x vs ifree free) "H". iDestruct "H" as (sp) "[_ H]".
      iNext. iApply (wp_fptr_frame with "[] H"). iIntros (res) "H".
      iApply (interp_frame with "[] H"). iIntros "H". iExists sp. iExact "H". }
    iIntros (acc r) "H". iDestruct "H" as (sp) "(P & %Hnn & B & A & H)".
    iApply (recv_ptr_sound _ _ (fun p => [| p = sp |])%I with "[P]").
    { rewrite operand_receive.unlock /=. iExists (Vptr sp).
      rewrite _at_primR. iDestruct "P" as "(_ & _ & $)". by iExists sp. }
    iIntros (ps ->).
    iApply (new_tail_sound with "M B A H HK"); done.
  Qed.
End with_cpp.

End new_delete_sound_F.
