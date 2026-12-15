(*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)

(** * Soundness of the rules for run-time type information

The rules for <<dynamic_cast>> ([logic/expr.v]).

The machine evaluates the operand, then reads the dynamic type of the object
from the memory ([mem_derivation]), as a virtual call does ([plan_vcall]).
The law [mem_interp_derivation] connects [mem_derivation] to the
[derivationR] that [with_mdc] reads. The machine computes the result with the
function of the rule ([dyncast], [dyncast_res]); thus the proof is a rewrite.

- No derivation in the memory: no step (undefined behavior,
  [basic.life]/7, [expr.dynamic.cast]/6).
- A failed cast to a pointer: the null pointer.
- A failed cast to a reference throws <<std::bad_cast>>. The machine has no
  exceptions and the rule is [UNSUPPORTED]: the machine loops.
- An undetermined result ([dyncast] is [None]): the machine loops. *)

Require Import skylabs.iris.extra.proofmode.proofmode.
Require Import skylabs.iris.extra.bi.errors.

Require Import skylabs.lang.cpp.logic.
Require Import skylabs.lang.cpp.logic.dispatch.
Require Import skylabs.lang.cpp.model.opsem.sound_base.
Require Import skylabs.lang.cpp.model.opsem.aux_sound.
Require Import skylabs.lang.cpp.model.opsem.expr_cast_sound.

Module Type rtti_sound_F (Import Mem : OPSEM_MEM) (Import Env : OPSEM_ENV Mem)
    (Import aux_sound : aux_sound_F Mem Env)
    (Import expr_cast_sound : expr_cast_sound_F Mem Env aux_sound).
Import Env.WPE Env.const Env.builtins Env.cptr Env.destroy Env.initializers Env.call Env.func Env.atomics Env.E Env.S Env.E__newdelete Env.E__bitfield.

#[local] Set Printing Coercions.
#[local] Arguments ERROR {_ _} _%_bs.
#[local] Arguments UNSUPPORTED {_ _} _%_bs.
#[local] Arguments UNREACHABLE {_ _} _%_bs.

Section with_cpp.
  Context {thread_info : biIndex} {Σ : gFunctors} {CL : cpp_logic thread_info Σ}.
  Context {σ : genv}.


  (** The statement of the axiom [ax] of BRiCk. *)
  #[local] Notation RULE ax :=
    ltac:(let T := type of (ax thread_info Σ CL σ) in exact T) (only parsing).

  (** ** <<dynamic_cast>> *)

  (** The step of [KFdyncast] for a pointer that is not null. The machine
      reads the derivation [mdc] that [with_mdc] gives
      ([mem_interp_derivation]). The typing fact for the null pointer is a
      premise. *)
  Lemma dyncast_ret_sound (E : Expr) ty src ot (p : ptr) free
      (Q : val -> FreeTemps -> epred) K Φ :
    ty_eq (type_of E) (Tptr ty) ->
    (⊢ has_type (Vptr nullptr) (Tptr ty)) ->
    p <> nullptr ->
    with_mdc p src (fun mdc =>
      match dyncast_res σ mdc ot with
      | Some (Some off) => has_type (Vptr (p ,, off)) (Tptr ty) ** Q (Vptr (p ,, off)) free
      | Some None => Q (Vptr nullptr) free
      | None => True
      end) -∗
    (∀ v free, has_type v (type_of E) -∗ Q v free -∗
       ∀ w, [| val_related (type_of E) v w |] -∗ WPm (Fret (Rval w free), K) Φ) -∗
    WPm (Fret (Rval (Vptr p) free), KFdyncast src ot :: K) Φ.
  Proof.
    iIntros (Hty Hnull Hp) "H HK". rewrite /with_mdc.
    iDestruct "H" as (mdc) "H".
    iApply (mwp_mem _ _
      (match dyncast_res σ mdc ot with
       | Some (Some off) => (Fret (Rval (Vptr (p ,, off)) free), K)
       | Some None => (Fret (Rval (Vptr nullptr) free), K)
       | None => (Floop, K)
       end)); first by rewrite /= bool_decide_false.
    iSplit.
    - iIntros (m) "Hm". iDestruct "H" as "[H _]".
      iDestruct "H" as (q) "(D & %Hne & _)".
      iDestruct (mem_interp_derivation with "Hm D") as %Hd; first done.
      iPureIntro. split.
      + exists mdc. split; first done. split; first exact/Hd. done.
      + by move=> c' [mdc' [_ [/Hd -> ->]]].
    - iDestruct "H" as "[_ H]". iNext.
      destruct (dyncast_res σ mdc ot) as [[off|]|].
      + iDestruct "H" as "[T Q]". iApply ("HK" with "[T] Q"); last done.
        by iApply (has_type_ty_eq _ _ _ Hty).
      + iApply ("HK" with "[] H"); last done.
        iApply (has_type_ty_eq _ _ _ Hty). iApply Hnull.
      + by iApply mwp_loop.
  Qed.

  (** The evaluation of the operand, then [dyncast_ret_sound]. [R] is the
      postcondition of the rule for the object that is not null. *)
  Lemma dyncast_ptr_sound tu ρ (E e : Expr) ty src ot (Q : val -> FreeTemps -> epred) :
    (forall tu' ρ' K, static_ok VCo E = true ->
       plan σ (Feval VCo tu' ρ' E, K) = Atau (Feval VCo tu' ρ' e, KFdyncast src ot :: K)) ->
    (static_ok VCo E = true -> ty_eq (type_of E) (Tptr ty)) ->
    is_ptr_type (type_of e) ->
    (⊢ has_type (Vptr nullptr) (Tptr ty)) ->
    wp_operand tu ρ e (fun v free =>
      Exists p, [| v = Vptr p |] **
      if bool_decide (p = nullptr) then Q (Vptr nullptr) free
      else with_mdc p src (fun mdc =>
        match dyncast_res σ mdc ot with
        | Some (Some off) => has_type (Vptr (p ,, off)) (Tptr ty) ** Q (Vptr (p ,, off)) free
        | Some None => Q (Vptr nullptr) free
        | None => True
        end))
    ⊢ wp_operand tu ρ E Q.
  Proof.
    move=> Hplan Hty' Hptr Hnull. rewrite wp_operand_unseal.
    iIntros "H" (tu' Hsub) "#M". iIntros (K Φ) "HK".
    destruct (static_ok VCo E) eqn:Hok; last by iApply mwp_loop; rewrite /= Hok.
    have Hty := Hty' eq_refl.
    iApply mwp_tau; first by rewrite Hplan. iNext.
    iApply ("H" $! tu' with "[//] M"). iIntros (v free) "_ H". iIntros (w Hw).
    iDestruct "H" as (p ->) "H".
    have <- : Vptr p = w by apply: val_related_ptr_type Hw.
    case: (bool_decide_reflect (p = nullptr)) => [->|Hp].
    - iApply mwp_tau; first by rewrite /= bool_decide_true. iNext. iApply ("HK" with "[] H"); last done.
      iApply (has_type_ty_eq _ _ _ Hty). iApply Hnull.
    - by iApply (dyncast_ret_sound with "H HK").
  Qed.

  Lemma unptr_is_ptr_type t src :
    drop_qualifiers <$> unptr t = Some (Tnamed src) -> is_ptr_type t.
  Proof.
    rewrite /unptr /is_ptr_type. by destruct (drop_qualifiers t).
  Qed.

  (** The rule [wp_operand_cast_dynamic_ptr] with two typing facts that it
      does not give: [has_type] of the null pointer at [Tptr ty], and
      [has_type] of the result of a cast that succeeds. *)
  Lemma wp_operand_cast_dynamic_ptr_typed_sound tu ρ e ty Q :
    (⊢ has_type (Vptr nullptr) (Tptr ty)) ->
    match drop_qualifiers <$> unptr (type_of e), drop_qualifiers ty with
    | Some (Tnamed src), Tnamed target =>
        wp_operand tu ρ e (fun v free =>
          Exists p, [| v = Vptr p |] **
          if bool_decide (p = nullptr) then Q (Vptr nullptr) free
          else with_mdc p src (fun mdc =>
            match dyncast mdc target with
            | Some (Some r) => dyncast_at p r (fun r => has_type (Vptr r) (Tptr ty) ** Q (Vptr r) free)
            | Some None => Q (Vptr nullptr) free
            | None => UNSUPPORTED ("dynamic_cast: undetermined result", mdc, target)
            end))
    | _, _ => ERROR "dynamic_cast: not a cast between pointers to classes"
    end
    ⊢ wp_operand tu ρ (Ecast (Cdynamic (Tptr ty)) e) Q.
  Proof.
    move=> Hnull. iIntros "H".
    destruct (drop_qualifiers <$> unptr (type_of e)) as [[]|] eqn:Hu;
      try by iDestruct (ERROR_elim with "H") as "[]".
    destruct (drop_qualifiers ty) eqn:Ht; try by iDestruct (ERROR_elim with "H") as "[]".
    iApply (dyncast_ptr_sound _ _ _ e ty gn (Some gn0) with "[H]").
    - move=> tu' ρ' K Hok. by rewrite /= Hok Hu Ht.
    - move=> Hok. by apply Is_true_true.
    - exact: unptr_is_ptr_type Hu.
    - done.
    - iApply (wp_operand_frame with "[] H"); first done. iIntros (v free) "H".
      iDestruct "H" as (p) "[$ H]". case_bool_decide; first done.
      iApply (with_mdc_frame with "[] H"). iIntros (mdc) "H /=".
      rewrite /dyncast_res. case: (dyncast mdc gn0) => [[[off|ph src tgt]|]|] //.
  Qed.

  (** TODO(discrepancy): the rule does not give the typing facts of the
      result. [wp_operand] needs [has_type v (type_of e)] for its result
      ([wp_operand_well_typed]), but the rule gives [Q (Vptr (p ,, off))]
      without [has_type (Vptr (p ,, off)) (Tptr ty)], and the logic cannot
      derive it ([derivationR] gives only [svalidR] at [p], nothing at
      [p ,, off]). A null result needs [has_type (Vptr nullptr) (Tptr ty)],
      which needs an alignment of [ty] (the gap of
      [wp_operand_cast_null] in [expr_cast_sound.v]). The smallest fix
      to BRiCk: give [has_type (Vptr (p ,, off)) (Tptr ty) ** Q (Vptr (p ,,
      off)) free], as [wp_operand_cast_base2derived] does, and make
      [has_type_ptr'] accept the null pointer at each pointer type. The
      machine part is [wp_operand_cast_dynamic_ptr_typed_sound]. *)
  Lemma wp_operand_cast_dynamic_ptr : RULE (@E_rules.wp_operand_cast_dynamic_ptr).
  Proof.
    intros tu ρ e ty Q.
  Admitted.

  Lemma has_type_null_void ty :
    drop_qualifiers ty = Tvoid -> ⊢ has_type (Vptr nullptr) (Tptr ty).
  Proof.
    move=> Hd. rewrite has_type_erase_qualifiers /=.
    have := ty_eq_erase _ _ (ty_eq_drop_r ty). rewrite Hd /= => ->.
    iApply has_type_null_ok. right. exists Tvoid. split; first done.
    rewrite align_of_void. by eexists.
  Qed.

  (** The rule [wp_operand_cast_dynamic_void] with the typing fact of the
      result that it does not give. *)
  Lemma wp_operand_cast_dynamic_void_typed_sound tu ρ e ty Q :
    match drop_qualifiers <$> unptr (type_of e), drop_qualifiers ty with
    | Some (Tnamed src), Tvoid =>
        wp_operand tu ρ e (fun v free =>
          Exists p, [| v = Vptr p |] **
          if bool_decide (p = nullptr) then Q (Vptr nullptr) free
          else with_mdc p src (fun mdc =>
            match mdc with
            | most_derived :: path =>
                match path_shape_of σ.(genv_tu) most_derived path with
                | Some NvPath =>
                    has_type (Vptr (p ,, base_to_derived most_derived path)) (Tptr ty) **
                    Q (Vptr (p ,, base_to_derived most_derived path)) free
                | Some (VbPath vb rest) =>
                    Exists pd, vbase_ptr most_derived vb pd (p ,, base_to_derived vb rest) **
                      ((Exists q, pd |-> derivationR most_derived [most_derived] q ** True) //\\
                       has_type (Vptr pd) (Tptr ty) ** Q (Vptr pd) free)
                | None => UNSUPPORTED ("dynamic_cast<void*>: unknown class on the path", mdc)
                end
            | [] => UNREACHABLE "dynamic_cast: empty most-derived path"
            end))
    | _, _ => ERROR "dynamic_cast: not a cast from a pointer to a class to a pointer to void"
    end
    ⊢ wp_operand tu ρ (Ecast (Cdynamic (Tptr ty)) e) Q.
  Proof.
    iIntros "H".
    destruct (drop_qualifiers <$> unptr (type_of e)) as [[]|] eqn:Hu;
      try by iDestruct (ERROR_elim with "H") as "[]".
    destruct (drop_qualifiers ty) eqn:Ht; try by iDestruct (ERROR_elim with "H") as "[]".
    iApply (dyncast_ptr_sound _ _ _ e ty gn None with "[H]").
    - move=> tu' ρ' K Hok. by rewrite /= Hok Hu Ht.
    - move=> Hok. by apply Is_true_true.
    - exact: unptr_is_ptr_type Hu.
    - exact: has_type_null_void.
    - iApply (wp_operand_frame with "[] H"); first done. iIntros (v free) "H".
      iDestruct "H" as (p) "[$ H]". case_bool_decide; first done.
      iApply (with_mdc_frame with "[] H"). iIntros (mdc) "H /=".
      case: mdc => [|md path] //=.
      by case: (path_shape_of (genv_tu σ) md path) => [[|vb rest]|].
  Qed.

  (** TODO(discrepancy): the same gap as
      [wp_operand_cast_dynamic_ptr] for the result that is not null:
      the rule does not give [has_type (Vptr (p ,, base_to_derived
      most_derived path)) (Tptr ty)]. (The null result is typed: <<void>>
      has an alignment.) The smallest fix to BRiCk: give that [has_type] to
      [Q]. The machine part is [wp_operand_cast_dynamic_void_typed_sound]. *)
  Lemma wp_operand_cast_dynamic_void : RULE (@E_rules.wp_operand_cast_dynamic_void).
  Proof.
    intros tu ρ e ty Q.
  Admitted.

  (** The step of [KFdyncast_loc]: the machine reads the derivation [mdc]
      that [with_mdc] gives. *)
  Lemma dyncast_loc_ret_sound (E : Expr) ty src target (p : ptr) free
      (Q : ptr -> FreeTemps -> epred) K Φ :
    ty_eq (type_of E) ty ->
    with_mdc p src (fun mdc =>
      match dyncast_res σ mdc (Some target) with
      | Some (Some off) => reference_to ty (p ,, off) ** Q (p ,, off) free
      | _ => True
      end) -∗
    (∀ p free, reference_to (type_of E) p -∗ Q p free -∗ WPm (Fret (Rloc p free), K) Φ) -∗
    WPm (Fret (Rloc p free), KFdyncast_loc src target :: K) Φ.
  Proof.
    iIntros (Hty) "H HK". rewrite /with_mdc.
    iDestruct "H" as (mdc) "H".
    iApply (mwp_mem _ _
      (match dyncast_res σ mdc (Some target) with
       | Some (Some off) => (Fret (Rloc (p ,, off) free), K)
       | _ => (Floop, K)
       end)); first done.
    iSplit.
    - iIntros (m) "Hm". iDestruct "H" as "[H _]".
      iDestruct "H" as (q) "(D & %Hne & _)".
      iDestruct (mem_interp_derivation with "Hm D") as %Hd; first done.
      iPureIntro. split.
      + exists mdc. split; first done. split; first exact/Hd. done.
      + by move=> c' [mdc' [_ [/Hd -> ->]]].
    - iDestruct "H" as "[_ H]". iNext.
      destruct (dyncast_res σ mdc (Some target)) as [[off|]|].
      + iDestruct "H" as "[R Q]". iApply ("HK" with "[R] Q").
        by rewrite (reference_to_ty_eq _ _ _ Hty).
      + by iApply mwp_loop.
      + by iApply mwp_loop.
  Qed.

  Lemma dyncast_glval_sound tu ρ vc (E e : Expr) ty src target (Q : ptr -> FreeTemps -> epred) :
    (forall tu' ρ' K, static_ok vc E = true ->
       plan σ (Feval vc tu' ρ' E, K) = plan_dyncast_ref tu' ρ' ty e K) ->
    (static_ok vc E = true -> ty_eq (type_of E) ty) ->
    drop_qualifiers (type_of e) = Tnamed src -> drop_qualifiers ty = Tnamed target ->
    wp_glval tu ρ e (fun p free => with_mdc p src (fun mdc =>
      match dyncast_res σ mdc (Some target) with
      | Some (Some off) => reference_to ty (p ,, off) ** Q (p ,, off) free
      | _ => True
      end))
    ⊢ wp_glval_m vc tu ρ E Q.
  Proof.
    move=> Hplan Hty' Hd Ht. rewrite /wp_glval wp_lval_unseal wp_xval_unseal.
    iIntros "H" (tu' Hsub) "#M". iIntros (K Φ) "HK".
    destruct (static_ok vc E) eqn:Hok; last by iApply mwp_loop; rewrite /= Hok.
    have Hty := Hty' eq_refl.
    destruct (valcat_of e) eqn:Hvc.
    2: by iApply mwp_loop; rewrite Hplan // /plan_dyncast_ref Hd Ht /glval_cat Hvc.
    all: iApply mwp_tau; first by rewrite Hplan // /plan_dyncast_ref Hd Ht /glval_cat Hvc.
    all: iNext; iApply ("H" $! tu' with "[//] M"); iIntros (p free) "_ H".
    all: by iApply (dyncast_loc_ret_sound with "H HK").
  Qed.

  (** The rule [wp_lval_cast_dynamic_ref] with the typing fact of the result
      that it does not give. *)
  Lemma wp_lval_cast_dynamic_ref_typed_sound tu ρ e ty Q :
    match drop_qualifiers (type_of e), drop_qualifiers ty with
    | Tnamed src, Tnamed target =>
        wp_glval tu ρ e (fun p free =>
          with_mdc p src (fun mdc =>
            match dyncast mdc target with
            | Some (Some r) => dyncast_at p r (fun r => reference_to ty r ** Q r free)
            | Some None => UNSUPPORTED ("dynamic_cast: failing cast to a reference throws std::bad_cast", mdc, target)
            | None => UNSUPPORTED ("dynamic_cast: undetermined result", mdc, target)
            end))
    | _, _ => ERROR "dynamic_cast: not a cast between glvalues of class type"
    end
    ⊢ wp_lval tu ρ (Ecast (Cdynamic (Tref ty)) e) Q.
  Proof.
    iIntros "H". rewrite wp_lval_unseal /wp_lval_m.
    destruct (drop_qualifiers (type_of e)) eqn:Hd; try by iDestruct (ERROR_elim with "H") as "[]".
    destruct (drop_qualifiers ty) eqn:Ht; try by iDestruct (ERROR_elim with "H") as "[]".
    iApply (dyncast_glval_sound _ _ _ _ e ty gn gn0 with "[H]").
    - move=> tu' ρ' K Hok. by rewrite /= Hok.
    - move=> Hok. by apply Is_true_true.
    - done.
    - done.
    - iApply (wp_glval_frame with "[] H"); first done. iIntros (p free) "H".
      iApply (with_mdc_frame with "[] H"). iIntros (mdc) "H /=".
      rewrite /dyncast_res. case: (dyncast mdc gn0) => [[[off|ph src tgt]|]|] //.
  Qed.

  Lemma wp_xval_cast_dynamic_ref_typed_sound tu ρ e ty Q :
    match drop_qualifiers (type_of e), drop_qualifiers ty with
    | Tnamed src, Tnamed target =>
        wp_glval tu ρ e (fun p free =>
          with_mdc p src (fun mdc =>
            match dyncast mdc target with
            | Some (Some r) => dyncast_at p r (fun r => reference_to ty r ** Q r free)
            | Some None => UNSUPPORTED ("dynamic_cast: failing cast to a reference throws std::bad_cast", mdc, target)
            | None => UNSUPPORTED ("dynamic_cast: undetermined result", mdc, target)
            end))
    | _, _ => ERROR "dynamic_cast: not a cast between glvalues of class type"
    end
    ⊢ wp_xval tu ρ (Ecast (Cdynamic (Trv_ref ty)) e) Q.
  Proof.
    iIntros "H". rewrite wp_xval_unseal /wp_xval_m.
    destruct (drop_qualifiers (type_of e)) eqn:Hd; try by iDestruct (ERROR_elim with "H") as "[]".
    destruct (drop_qualifiers ty) eqn:Ht; try by iDestruct (ERROR_elim with "H") as "[]".
    iApply (dyncast_glval_sound _ _ _ _ e ty gn gn0 with "[H]").
    - move=> tu' ρ' K Hok. by rewrite /= Hok.
    - move=> Hok. by apply Is_true_true.
    - done.
    - done.
    - iApply (wp_glval_frame with "[] H"); first done. iIntros (p free) "H".
      iApply (with_mdc_frame with "[] H"). iIntros (mdc) "H /=".
      rewrite /dyncast_res. case: (dyncast mdc gn0) => [[[off|ph src tgt]|]|] //.
  Qed.

  (** TODO(discrepancy): the rule does not give the typing fact of the
      result. [wp_lval] needs [reference_to (type_of e) p] for its result
      ([wp_lval_well_typed]), but the rule gives [Q (p ,, off) free] without
      [reference_to ty (p ,, off)], and the logic cannot derive it
      ([derivationR] gives only [svalidR] at [p]). The smallest fix to
      BRiCk: give [reference_to ty (p ,, off) ** Q (p ,, off) free], as
      [wp_lval_cast_base2derived] does. The machine part is
      [wp_lval_cast_dynamic_ref_typed_sound]. *)
  Lemma wp_lval_cast_dynamic_ref : RULE (@E_rules.wp_lval_cast_dynamic_ref).
  Proof.
    intros tu ρ e ty Q.
  Admitted.

  (** TODO(discrepancy): the same gap as [wp_lval_cast_dynamic_ref].
      The machine part is [wp_xval_cast_dynamic_ref_typed_sound]. *)
  Lemma wp_xval_cast_dynamic_ref : RULE (@E_rules.wp_xval_cast_dynamic_ref).
  Proof.
    intros tu ρ e ty Q.
  Admitted.

  (** ** <<typeid>> *)

  (** The step of [Ftypeinfo]: the location of the <<std::type_info>>
      object ([mem_interp_type_info]), or a loop. *)
  Lemma typeinfo_sound ty t free (Q : ptr -> FreeTemps -> epred) K Φ :
    (Forall p : ptr, p |-> type_infoR ty -* Q p free) -∗
    (∀ p free, reference_to t p -∗ Q p free -∗ WPm (Fret (Rloc p free), K) Φ) -∗
    WPm (Ftypeinfo ty t free, K) Φ.
  Proof.
    iIntros "H HK". iApply mwp_lift_nomem; first done.
    iSplit.
    - iIntros (m) "_ !%". rewrite /mstep /=. split.
      + exists (Floop, K). split; last done. by right.
      + by move=> ?? [_ ->].
    - iIntros "!>" (m c'). rewrite /mstep /=.
      iIntros ([[[p [Hti ->]]| ->] _]) "Hm".
      + iDestruct (mem_interp_type_info with "Hm") as "($ & T & R)"; first done.
        iApply ("HK" with "R"). by iApply "H".
      + iFrame "Hm". by iApply mwp_loop.
  Qed.

  Lemma wp_lval_typeid_type : RULE (@E__typeid.wp_lval_typeid_type).
  Proof.
    intros tu ρ ty t Q. rewrite wp_lval_unseal.
    iIntros "H" (tu' Hsub) "#M". iIntros (K Φ) "HK".
    destruct (static_ok VCl (Etypeid (inl ty) t)) eqn:Hok;
      last by iApply mwp_loop; rewrite /= Hok.
    have Hty : ty_eq (type_of (Etypeid (inl ty) t)) t by apply Is_true_true.
    destruct (typeid_ok ty) eqn:Hti; last by iApply mwp_loop; rewrite /= Hok Hti.
    iApply mwp_tau; first by rewrite /= Hok Hti. iNext.
    iApply (typeinfo_sound with "H"). iIntros (p free) "R Q".
    iApply ("HK" with "[R] Q"). by rewrite (reference_to_ty_eq _ _ _ Hty).
  Qed.

  (** The step of [KFtypeid]: the machine reads the derivation [mdc] that
      [with_mdc] gives, then [Ftypeinfo] for the most-derived class. *)
  Lemma typeid_ret_sound (E : Expr) cls t (p : ptr) free (Q : ptr -> FreeTemps -> epred) K Φ :
    ty_eq (type_of E) t ->
    with_mdc p cls (fun mdc =>
      match mdc with
      | most_derived :: _ =>
          if typeid_ok (Tnamed most_derived)
          then Forall ti : ptr, ti |-> type_infoR (Tnamed most_derived) -* Q ti free
          else UNSUPPORTED ("typeid: dynamic type outside typeid_ok", most_derived)
      | [] => UNREACHABLE "typeid: empty most-derived path"
      end) -∗
    (∀ p free, reference_to (type_of E) p -∗ Q p free -∗ WPm (Fret (Rloc p free), K) Φ) -∗
    WPm (Fret (Rloc p free), KFtypeid cls t :: K) Φ.
  Proof.
    iIntros (Hty) "H HK". rewrite /with_mdc.
    iDestruct "H" as (mdc) "H".
    iApply (mwp_mem _ _
      (match mdc with
       | most_derived :: _ =>
           if typeid_ok (Tnamed most_derived)
           then (Ftypeinfo (Tnamed most_derived) t free, K)
           else (Floop, K)
       | nil => (Floop, K)
       end)); first done.
    iSplit.
    - iIntros (m) "Hm". iDestruct "H" as "[H _]".
      iDestruct "H" as (q) "(D & %Hne & _)".
      iDestruct (mem_interp_derivation with "Hm D") as %Hd; first done.
      iPureIntro. split.
      + exists mdc. split; first done. split; first exact/Hd. done.
      + by move=> c' [mdc' [_ [/Hd -> ->]]].
    - iDestruct "H" as "[_ H]". iNext.
      destruct mdc as [|md path]; first by iApply mwp_loop.
      destruct (typeid_ok (Tnamed md)); last by iApply mwp_loop.
      iApply (typeinfo_sound with "H"). iIntros (pti free') "R Q".
      iApply ("HK" with "[R] Q"). by rewrite (reference_to_ty_eq _ _ _ Hty).
  Qed.

  Lemma wp_lval_typeid_expr : RULE (@E__typeid.wp_lval_typeid_expr).
  Proof.
    intros tu ρ e t Q. rewrite wp_lval_unseal.
    iIntros "H" (tu' Hsub) "#M". iIntros (K Φ) "HK".
    destruct (static_ok VCl (Etypeid (inr e) t)) eqn:Hok;
      last by iApply mwp_loop; rewrite /= Hok.
    have Hty : ty_eq (type_of (Etypeid (inr e) t)) t by apply Is_true_true.
    destruct (drop_qualifiers (type_of e)) eqn:Hd;
      try by iDestruct (ERROR_elim with "H") as "[]".
    rewrite /wp_glval wp_lval_unseal wp_xval_unseal.
    destruct (valcat_of e) eqn:Hvc.
    2: by iApply mwp_loop; rewrite /= Hok Hd /glval_cat Hvc.
    all: iApply mwp_tau; first by rewrite /= Hok Hd /glval_cat Hvc.
    all: iNext; iApply ("H" $! tu' with "[//] M"); iIntros (p free) "_ H".
    all: by iApply (typeid_ret_sound with "H HK").
  Qed.
End with_cpp.

End rtti_sound_F.
