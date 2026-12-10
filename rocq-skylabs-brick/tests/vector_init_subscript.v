(*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)
Require Import skylabs.prelude.base.
Require Import skylabs.iris.extra.proofmode.proofmode.
Require Import skylabs.lang.cpp.syntax.
Require Import skylabs.lang.cpp.syntax.supported.
Require Import skylabs.lang.cpp.syntax.typing.
Require Import skylabs.lang.cpp.syntax.typed.
Require Import skylabs.lang.cpp.notations.
Require Import skylabs.lang.cpp.code_notations.
Require Import skylabs.lang.cpp.logic.
Require Import skylabs.lang.cpp.logic.raw.
Require Import skylabs.lang.cpp.parser.
Require Import skylabs.lang.cpp.parser.plugin.cpp2v.

#[check_types]
cpp.prog source flags "-std=c++20 --target=x86_64-linux-gnu" prog cpp:{{
using Vu64x4 = unsigned long __attribute__((vector_size(32)));

Vu64x4 make_vec();
unsigned long read_lval(Vu64x4 &v, int i) { return v[i]; }
unsigned long read_const_lval(const Vu64x4 &v, int i) { return v[i]; }
unsigned long read_xval(Vu64x4 &&v, int i) { return static_cast<Vu64x4 &&>(v)[i]; }
unsigned long read_prval(int i) { return make_vec()[i]; }
unsigned long read_zero_prval(int i) { return (Vu64x4{})[i]; }
void write_lval(Vu64x4 &v, int i, unsigned long x) { v[i] = x; }
unsigned long write_lval_ret(Vu64x4 &v, int i, unsigned long x) { return (v[i] = x); }
Vu64x4 zero_init() { return Vu64x4{}; }
}}.

Section tests.
  Context `{Σ : cpp_logic} {σ : genv} {Hmod : source ⊧ σ}.
  #[local] Open Scope cQp_scope.

  Notation Vu64x4 := (Tvector Tulong 4).

  (** All translated client functions pass [supported.check] with zero gaps
      and passed [cpp2v]'s [--check-types] above. *)
  Example vector_subscript_tu_supported :
    check.translation_unit source = check.OK.
  Proof. vm_compute. reflexivity. Qed.

  Example vector_subscript_decltype :
    decltype_of_expr (Esubscript (Evar "v"%pstring Vu64x4) (Eint 2 Tint) Tulong) =
    Tref Tulong := eq_refl.

  Example vector_subscript_valcat :
    valcat_of (Esubscript (Evar "v"%pstring Vu64x4) (Eint 2 Tint) Tulong) =
    Lvalue := eq_refl.

  Example const_vector_subscript_decltype :
    decltype_of_expr (Esubscript (Evar "v"%pstring (Tconst Vu64x4)) (Eint 2 Tint) (Tconst Tulong)) =
    Tref (Tconst Tulong) := eq_refl.

  Example xval_vector_subscript_valcat :
    valcat_of (Esubscript (Ecast (Cnoop (Trv_ref Vu64x4)) (Evar "v"%pstring Vu64x4)) (Eint 2 Tint) Tulong) =
    Xvalue := eq_refl.

  (** Under-aligned vectors are explicitly rejected by [of_subscript]. *)
  Example underaligned_vector_subscript_rejected :
    trace.runO (typed.decltype.of_expr source
      (Esubscript (Evar "v"%pstring (Trealigned 1 Vu64x4)) (Eint 0 Tint) Tulong)) = None.
  Proof. reflexivity. Qed.

  Example vector_zero_init_operand (tu : translation_unit) (ρ : region)
      (Q : val -> FreeTemps.t -> epred) :
    Q (Vvec (replicate 32 0%N)) FreeTemps.id
    |-- wp_operand tu ρ (Einitlist nil None Vu64x4) Q.
  Proof.
    apply (wp_operand_initlist_vector _ _ Tulong 4 32); [reflexivity | lia].
  Qed.

  Example vector_implicit_init_operand (tu : translation_unit) (ρ : region)
      (Q : val -> FreeTemps.t -> epred) :
    Q (Vvec (replicate 32 0%N)) FreeTemps.id
    |-- wp_operand tu ρ (Eimplicit_init Vu64x4) Q.
  Proof.
    apply (wp_operand_implicit_init_vector _ _ Tulong 4 32); [reflexivity | lia].
  Qed.

  Example vector_u64x4_elem_view q (elems : list Z) :
    List.length elems = 4%nat ->
    List.Forall (fun v => has_type_prop (σ:=σ) (Vint v) Tulong) elems ->
    primR Vu64x4 q (Vvec (uint_vec_bytes σ int_rank.Ilong elems)) -|-
    type_ptrR Vu64x4 **
    arrayR Tulong (fun v => primR Tulong q (Vint v)) elems.
  Proof.
    intros Hlen Hwf.
    destruct (align_of_size_of' (σ:=σ) Tulong 8 (size_of_int _ _)) as (eal & Heal & _ & Hdiv8).
    have Hval : align_of (σ:=σ) Vu64x4 = Some 32%N.
    { by apply (align_of_vector Tulong 4 32). }
    have Hdiv32 : (eal | 32)%N.
    { eapply N.divide_trans; [exact Hdiv8 | exists 4%N; lia]. }
    exact: (decode_vector_uint_elemsR q int_rank.Ilong 4 32 eal elems
      ltac:(lia) Hval Heal Hdiv32 Hlen Hwf).
  Qed.

  (** Whole-vector read WP proof matching translated [read_lval(Vu64x4 &v, int i)]:
      requires fractional [q] ownership of the entire vector [v]. *)
  Example wp_read_lval_expr (ρ : region) (vp : ptr) (q : cQp.t)
      (bs : list N) (i v : Z) (Q : val -> epred) :
    (0 <= i < 4)%Z ->
    has_type_prop (σ:=σ) (Vint v) Tulong ->
    raw_bytes_of_val σ Tulong (Vint v)
      (raw_int_byte <$> take 8 (drop (Z.to_nat i * 8) bs)) ->
    _local ρ "v" |-> primR (Tref Vu64x4) 1$m (Vref vp) **
    _local ρ "i" |-> primR Tint 1$m (Vint i) **
    vp |-> primR Vu64x4 q (Vvec bs) **
    (_local ρ "v" |-> primR (Tref Vu64x4) 1$m (Vref vp) -*
     _local ρ "i" |-> primR Tint 1$m (Vint i) -*
     vp |-> primR Vu64x4 q (Vvec bs) -*
     Q (Vint v))
    |-- wp_operand source ρ
          (Ecast Cl2r
            (Esubscript (Evar "v" (Tref Vu64x4))
              (Ecast Cl2r (Evar "i" Tint)) Tulong))
          (fun r free => interp source free (Q r)).
  Proof.
    intros Hi Htv Hraw.
    iIntros "(Hv & Hi & Hvec & HQ)".
    iApply wp_operand_cast_l2r_subscript_vector;
      [reflexivity | reflexivity | reflexivity | exact (size_of_int _ _) | cbn; lia |].
    rewrite /eval2 /= /wp_glval /=.
    iApply wp_lval_var. rewrite /read_decl /=.
    iExists vp. iSplit; first by (iExists 1$m; iFrame "Hv").
    rewrite /wp_int.
    iApply wp_operand_cast_l2r_prim. rewrite /wp_glval /=.
    iApply wp_lval_var. rewrite /read_decl /=.
    iDestruct (observe (reference_to Tint (_local ρ "i")) with "Hi") as "#Hri".
    iSplitR; first by iExact "Hri".
    iExists (Vint i). iSplit; first by (iExists 1$m; iFrame "Hi").
    iExists i. iSplit; first done.
    iSplit; first done.
    iExists bs, (Vint v). iSplit.
    - iExists q. iFrame "Hvec". iPureIntro. auto.
    - rewrite -interp_intro_seq -!interp_intro_id.
      iApply ("HQ" with "Hv Hi Hvec").
  Qed.

  (** Whole-vector read WP proof matching translated [read_const_lval(const Vu64x4 &v, int i)]:
      requires const-fractional [q$c] ownership of the entire vector [v]. *)
  Example wp_read_const_lval_expr (ρ : region) (vp : ptr) (q : Qp)
      (bs : list N) (i v : Z) (Q : val -> epred) :
    (0 <= i < 4)%Z ->
    has_type_prop (σ:=σ) (Vint v) Tulong ->
    raw_bytes_of_val σ Tulong (Vint v)
      (raw_int_byte <$> take 8 (drop (Z.to_nat i * 8) bs)) ->
    _local ρ "v" |-> primR (Tref Vu64x4) 1$m (Vref vp) **
    _local ρ "i" |-> primR Tint 1$m (Vint i) **
    vp |-> primR Vu64x4 q$c (Vvec bs) **
    (_local ρ "v" |-> primR (Tref Vu64x4) 1$m (Vref vp) -*
     _local ρ "i" |-> primR Tint 1$m (Vint i) -*
     vp |-> primR Vu64x4 q$c (Vvec bs) -*
     Q (Vint v))
    |-- wp_operand source ρ
          (Ecast Cl2r
            (Esubscript (Evar "v" (Tref (Qconst Vu64x4)))
              (Ecast Cl2r (Evar "i" Tint)) (Qconst Tulong)))
          (fun r free => interp source free (Q r)).
  Proof.
    intros Hi Htv Hraw.
    iIntros "(Hv & Hi & Hvec & HQ)".
    iApply wp_operand_cast_l2r_subscript_vector;
      [reflexivity | reflexivity | reflexivity | exact (size_of_int _ _) | cbn; lia |].
    rewrite /eval2 /= /wp_glval /=.
    iApply wp_lval_var. rewrite /read_decl /=.
    iExists vp. iSplit; first by (iExists 1$m; iFrame "Hv").
    rewrite /wp_int.
    iApply wp_operand_cast_l2r_prim. rewrite /wp_glval /=.
    iApply wp_lval_var. rewrite /read_decl /=.
    iDestruct (observe (reference_to Tint (_local ρ "i")) with "Hi") as "#Hri".
    iSplitR; first by iExact "Hri".
    iExists (Vint i). iSplit; first by (iExists 1$m; iFrame "Hi").
    iExists i. iSplit; first done.
    iSplit; first done.
    iExists bs, (Vint v). iSplit.
    - iExists q$c. iFrame "Hvec". iPureIntro. auto.
    - rewrite -interp_intro_seq -!interp_intro_id.
      iApply ("HQ" with "Hv Hi Hvec").
  Qed.

  (** Whole-vector read WP proof matching translated [read_xval(Vu64x4 &&v, int i)]:
      exercises [wp_glval] dispatching to [wp_xval] on an xvalue vector base. *)
  Example wp_read_xval_expr (ρ : region) (vp : ptr) (q : cQp.t)
      (bs : list N) (i v : Z) (Q : val -> epred) :
    (0 <= i < 4)%Z ->
    has_type_prop (σ:=σ) (Vint v) Tulong ->
    raw_bytes_of_val σ Tulong (Vint v)
      (raw_int_byte <$> take 8 (drop (Z.to_nat i * 8) bs)) ->
    _local ρ "v" |-> primR (Tref Vu64x4) 1$m (Vref vp) **
    _local ρ "i" |-> primR Tint 1$m (Vint i) **
    vp |-> primR Vu64x4 q (Vvec bs) **
    (_local ρ "v" |-> primR (Tref Vu64x4) 1$m (Vref vp) -*
     _local ρ "i" |-> primR Tint 1$m (Vint i) -*
     vp |-> primR Vu64x4 q (Vvec bs) -*
     Q (Vint v))
    |-- wp_operand source ρ
          (Ecast Cl2r
            (Esubscript
              (Eexplicit_cast cast_style.static (Trv_ref Vu64x4)
                (Ecast (Cnoop (Trv_ref Vu64x4)) (Evar "v" (Trv_ref Vu64x4))))
              (Ecast Cl2r (Evar "i" Tint)) Tulong))
          (fun r free => interp source free (Q r)).
  Proof.
    intros Hi Htv Hraw.
    iIntros "(Hv & Hi & Hvec & HQ)".
    iApply wp_operand_cast_l2r_subscript_vector;
      [reflexivity | reflexivity | reflexivity | exact (size_of_int _ _) | cbn; lia |].
    rewrite /eval2 /= /wp_glval /=.
    iApply wp_xval_explicit_cast.
    iApply wp_xval_cast_noop.
    rewrite /wp_glval /=.
    iApply wp_lval_var. rewrite /read_decl /=.
    iExists vp. iSplit; first by (iExists 1$m; iFrame "Hv").
    iDestruct (observe (reference_to Vu64x4 vp) with "Hvec") as "#Hrv".
    iSplitR; first by iExact "Hrv".
    rewrite /wp_int.
    iApply wp_operand_cast_l2r_prim. rewrite /wp_glval /=.
    iApply wp_lval_var. rewrite /read_decl /=.
    iDestruct (observe (reference_to Tint (_local ρ "i")) with "Hi") as "#Hri".
    iSplitR; first by iExact "Hri".
    iExists (Vint i). iSplit; first by (iExists 1$m; iFrame "Hi").
    iExists i. iSplit; first done.
    iSplit; first done.
    iExists bs, (Vint v). iSplit.
    - iExists q. iFrame "Hvec". iPureIntro. auto.
    - rewrite -interp_intro_seq -!interp_intro_id.
      iApply ("HQ" with "Hv Hi Hvec").
  Qed.

  (** Whole-vector read WP proof on materialized temporary prvalue [(Vu64x4{})[i]]:
      exercises [wp_operand_clean], [wp_operand_cast_l2r_subscript_vector] on an
      [Ematerialize_temp ... Xvalue] base, [wp_xval_temp], [wp_operand_initlist_vector],
      and temporary cleanup via [FreeTemps.delete]. *)
  Example wp_read_zero_prval_expr (ρ : region) (i : Z) (Q : val -> epred) :
    (0 <= i < 4)%Z ->
    _local ρ "i" |-> primR Tint 1$m (Vint i) **
    (_local ρ "i" |-> primR Tint 1$m (Vint i) -* Q (Vint 0))
    |-- wp_operand source ρ
          (Eandclean
            (Ecast Cl2r
              (Esubscript
                (Ematerialize_temp
                  (Eexplicit_cast cast_style.functional Vu64x4
                    (Ecast (Cnoop Vu64x4) (Einitlist nil None Vu64x4))) Xvalue)
                (Ecast Cl2r (Evar "i" Tint)) Tulong)))
          (fun r free => interp source free (Q r)).
  Proof.
    intros Hi.
    iIntros "(Hi & HQ)".
    iApply wp_operand_clean.
    iApply wp_operand_cast_l2r_subscript_vector;
      [reflexivity | reflexivity | reflexivity | exact (size_of_int _ _) | cbn; lia |].
    rewrite /eval2 /= /wp_glval /=.
    iApply wp_xval_temp. iIntros (tmp).
    iApply (wp_initialize_intro_val _ _ Vu64x4 tmp); [done | done |].
    iApply wp_operand_explicit_cast.
    iApply wp_operand_cast_noop.
    iApply (wp_operand_initlist_vector _ _ Tulong 4 32 _ eq_refl ltac:(lia)).
    iSplit.
    { rewrite has_type_nonptr //. iPureIntro. apply has_vector_type;
        [rewrite length_replicate; lia | rewrite length_replicate; reflexivity | apply Forall_replicate; lia]. }
    iIntros "Htmp".
    iAssert (tmp |-> primR Vu64x4 1$m (Vvec (replicate 32 0%N))) with "[Htmp]" as "Htmp".
    { rewrite primR.unlock initializedR.unlock !_at_sep !_at_only_provable.
      iSplit; first done.
      iSplit.
      - rewrite _at_pureR has_type_nonptr //.
        iPureIntro. apply has_vector_type.
        + rewrite length_replicate. lia.
        + rewrite length_replicate. reflexivity.
        + apply Forall_replicate. lia.
      - iExact "Htmp". }
    rewrite /wp_int.
    iApply wp_operand_cast_l2r_prim. rewrite /wp_glval /=.
    iApply wp_lval_var. rewrite /read_decl /=.
    iDestruct (observe (reference_to Tint (_local ρ "i")) with "Hi") as "#Hri".
    iSplitR; first by iExact "Hri".
    iExists (Vint i). iSplit; first by (iExists 1$m; iFrame "Hi").
    iExists i. iSplit; first done.
    iSplit; first done.
    iExists (replicate 32 0%N), (Vint 0).
    iSplit.
    - iExists 1$m. iFrame "Htmp". iPureIntro.
      split; last first.
      { rewrite -has_int_type.
        rewrite /bitsize.bound /bitsize.min_val /bitsize.max_val /bits_min_val /bits_max_val /=. lia. }
      have Hslice : take 8 (drop (Z.to_nat i * 8) (replicate 32 0%N)) = replicate 8 0%N.
      { rewrite drop_replicate take_replicate. f_equal. lia. }
      rewrite Hslice fmap_replicate.
      exact: (raw_bytes_of_val_int_zeros int_rank.Ilong Unsigned).
    - rewrite -!interp_intro_seq -!interp_intro_id -interp_intro_delete.
      iApply (destroy_val_intro_val _ Vu64x4 tmp _ ltac:(done)).
      rewrite /=. iSplitL "Htmp".
      + iEval (rewrite primR_anyR anyR_tptstoR_val // decompose_type_unqual //= qualify_mut) in "Htmp".
        rewrite _at_exists. iExact "Htmp".
      + iApply ("HQ" with "Hi").
  Qed.

  (** Whole-vector write WP proof matching translated [write_lval(Vu64x4 &v, int i, unsigned long x)]:
      consumes exclusive [1$m] ownership of the ENTIRE initialized vector and
      restores it with lane [i]'s bytes spliced in (no scalar lane address). *)
  Example wp_write_lval_expr (ρ : region) (vp : ptr)
      (bs new_lbs : list N) (i x : Z) (Q : epred) :
    (0 <= i < 4)%Z ->
    has_type_prop (σ:=σ) (Vint x) Tulong ->
    raw_bytes_of_val σ Tulong (Vint x) (raw_int_byte <$> new_lbs) ->
    List.length new_lbs = 8%nat ->
    List.Forall (fun b => (b < 256)%N) new_lbs ->
    let off := (Z.to_nat i * 8)%nat in
    let bs' := take off bs ++ new_lbs ++ drop (off + 8) bs in
    _local ρ "v" |-> primR (Tref Vu64x4) 1$m (Vref vp) **
    _local ρ "i" |-> primR Tint 1$m (Vint i) **
    _local ρ "x" |-> primR Tulong 1$m (Vint x) **
    vp |-> primR Vu64x4 1$m (Vvec bs) **
    (_local ρ "v" |-> primR (Tref Vu64x4) 1$m (Vref vp) -*
     _local ρ "i" |-> primR Tint 1$m (Vint i) -*
     _local ρ "x" |-> primR Tulong 1$m (Vint x) -*
     vp |-> primR Vu64x4 1$m (Vvec bs') -* Q)
    |-- wp_discard source ρ
          (Eassign
            (Esubscript (Evar "v" (Tref Vu64x4))
              (Ecast Cl2r (Evar "i" Tint)) Tulong)
            (Ecast Cl2r (Evar "x" Tulong)) Tulong)
          (fun free => interp source free Q).
  Proof.
    intros Hi Htx Hraw Hlen Hbounds off bs'.
    iIntros "(Hv & Hi & Hx & Hvec & HQ)".
    iApply wp_discard_assign_subscript_vector;
      [reflexivity | reflexivity | reflexivity | exact (size_of_int _ _) | cbn; lia |].
    rewrite /eval2 /=.
    (* C++20 OOEqual evaluates RHS [x] before LHS [v[i]]. *)
    iApply wp_operand_cast_l2r_prim. rewrite /wp_glval /=.
    iApply wp_lval_var. rewrite /read_decl /=.
    iDestruct (observe (reference_to Tulong (_local ρ "x")) with "Hx") as "#Hrx".
    iSplitR; first by iExact "Hrx".
    iExists (Vint x). iSplit; first by (iExists 1$m; iFrame "Hx").
    iApply wp_lval_var. rewrite /read_decl /=.
    iExists vp. iSplit; first by (iExists 1$m; iFrame "Hv").
    rewrite /wp_int.
    iApply wp_operand_cast_l2r_prim. rewrite /wp_glval /=.
    iApply wp_lval_var. rewrite /read_decl /=.
    iDestruct (observe (reference_to Tint (_local ρ "i")) with "Hi") as "#Hri".
    iSplitR; first by iExact "Hri".
    iExists (Vint i). iSplit; first by (iExists 1$m; iFrame "Hi").
    iExists i. iSplit; first done.
    iSplit; first done.
    iExists bs, new_lbs.
    iSplit; first done. iSplit; first done. iSplit; first done. iSplit; first done.
    iFrame "Hvec".
    iIntros "Hvec'".
    rewrite -!interp_intro_seq -!interp_intro_id.
    iApply ("HQ" with "Hv Hi Hx Hvec'").
  Qed.

  (** Value-producing lane write WP proof matching translated
      [write_lval_ret(Vu64x4 &v, int i, unsigned long x) { return (v[i] = x); }]. *)
  Example wp_write_lval_ret_expr (ρ : region) (vp : ptr)
      (bs new_lbs : list N) (i x : Z) (Q : val -> epred) :
    (0 <= i < 4)%Z ->
    has_type_prop (σ:=σ) (Vint x) Tulong ->
    raw_bytes_of_val σ Tulong (Vint x) (raw_int_byte <$> new_lbs) ->
    List.length new_lbs = 8%nat ->
    List.Forall (fun b => (b < 256)%N) new_lbs ->
    let off := (Z.to_nat i * 8)%nat in
    let bs' := take off bs ++ new_lbs ++ drop (off + 8) bs in
    _local ρ "v" |-> primR (Tref Vu64x4) 1$m (Vref vp) **
    _local ρ "i" |-> primR Tint 1$m (Vint i) **
    _local ρ "x" |-> primR Tulong 1$m (Vint x) **
    vp |-> primR Vu64x4 1$m (Vvec bs) **
    (_local ρ "v" |-> primR (Tref Vu64x4) 1$m (Vref vp) -*
     _local ρ "i" |-> primR Tint 1$m (Vint i) -*
     _local ρ "x" |-> primR Tulong 1$m (Vint x) -*
     vp |-> primR Vu64x4 1$m (Vvec bs') -* Q (Vint x))
    |-- wp_operand source ρ
          (Ecast Cl2r
            (Eassign
              (Esubscript (Evar "v" (Tref Vu64x4))
                (Ecast Cl2r (Evar "i" Tint)) Tulong)
              (Ecast Cl2r (Evar "x" Tulong)) Tulong))
          (fun r free => interp source free (Q r)).
  Proof.
    intros Hi Htx Hraw Hlen Hbounds off bs'.
    iIntros "(Hv & Hi & Hx & Hvec & HQ)".
    iApply wp_operand_cast_l2r_assign_subscript_vector;
      [reflexivity | reflexivity | reflexivity | exact (size_of_int _ _) | cbn; lia |].
    rewrite /eval2 /=.
    iApply wp_operand_cast_l2r_prim. rewrite /wp_glval /=.
    iApply wp_lval_var. rewrite /read_decl /=.
    iDestruct (observe (reference_to Tulong (_local ρ "x")) with "Hx") as "#Hrx".
    iSplitR; first by iExact "Hrx".
    iExists (Vint x). iSplit; first by (iExists 1$m; iFrame "Hx").
    iApply wp_lval_var. rewrite /read_decl /=.
    iExists vp. iSplit; first by (iExists 1$m; iFrame "Hv").
    rewrite /wp_int.
    iApply wp_operand_cast_l2r_prim. rewrite /wp_glval /=.
    iApply wp_lval_var. rewrite /read_decl /=.
    iDestruct (observe (reference_to Tint (_local ρ "i")) with "Hi") as "#Hri".
    iSplitR; first by iExact "Hri".
    iExists (Vint i). iSplit; first by (iExists 1$m; iFrame "Hi").
    iExists i. iSplit; first done.
    iSplit; first done.
    iExists bs, new_lbs.
    iSplit; first done. iSplit; first done. iSplit; first done. iSplit; first done.
    iFrame "Hvec".
    iIntros "Hvec'".
    rewrite -!interp_intro_seq -!interp_intro_id.
    iApply ("HQ" with "Hv Hi Hx Hvec'").
  Qed.

  (** Statement-level bridges connecting translated [f.(f_body)] in [source]
      directly to the expression-level WP proofs above. *)
  #[local] Lemma wp_sseq_return_val (ρ : region) (e : Expr) (Q : Kpred) :
    get_return_type ρ = Tulong ->
    (Forall p : ptr,
      wp_operand source ρ e (fun r free =>
        interp source free
          (p |-> tptsto_fuzzyR Tulong 1$m r -* |> Q (ReturnVal p))))
    |-- wp source ρ (Sseq [Sreturn (Some e)]) Q.
  Proof.
    intros Hrty.
    iIntros "H".
    iApply wp_seq. rewrite wp_block_unfold /wp_block_head /=.
    iModIntro. iModIntro. iModIntro.
    rewrite /Kblock /Kblock_inner /Klabels /=. iApply wp_return. rewrite Hrty.
    iIntros (p).
    iApply (wp_initialize_intro_val _ _ Tulong p); [done | done |].
    iApply (wp_operand_frame with "[] [H]"); [done | | iApply ("H" $! p)].
    iIntros (r fs) "Hfs Hp".
    iApply (interp_frame with "[Hp] Hfs").
    iIntros "HK". cbn.
    iDestruct ("HK" with "Hp") as "HQ".
    iNext. by iModIntro.
  Qed.

  #[local] Lemma wp_sseq_expr_void (ρ : region) (e : Expr) (Q : Kpred) :
    wp_discard source ρ e (fun free => interp source free (Q Normal))
    |-- wp source ρ (Sseq [Sexpr e]) Q.
  Proof.
    iIntros "Hwp".
    iApply wp_seq. rewrite wp_block_unfold /wp_block_head /=.
    iModIntro. iModIntro. iModIntro.
    iApply wp_expr. iModIntro.
    iApply (wp_discard_frame with "[] Hwp"); [done |].
    iIntros (fs) "H".
    iApply (interp_frame with "[] H").
    iIntros "HQ". rewrite /Kblock /Kblock_inner /Klabels /= wp_block_unfold.
    iModIntro. iNext. iModIntro. by iModIntro.
  Qed.

  (** End-to-end body WP proof for translated [read_lval] looked up in [source]. *)
  Example wp_read_lval_from_source (ρ : region) (vp : ptr) (q : cQp.t)
      (bs : list N) (i v : Z) (Q : Kpred) :
    exists f body,
      source.(symbols) !!
        Nglobal (Nfunction function_qualifiers.N "read_lval" [Tref Vu64x4; Tint]) =
        Some (Ofunction f) /\
      f.(f_body) = Some (Impl body) /\
      (get_return_type ρ = f.(f_return) ->
       (0 <= i < 4)%Z ->
       has_type_prop (σ:=σ) (Vint v) Tulong ->
       raw_bytes_of_val σ Tulong (Vint v)
         (raw_int_byte <$> take 8 (drop (Z.to_nat i * 8) bs)) ->
       _local ρ "v" |-> primR (Tref Vu64x4) 1$m (Vref vp) **
       _local ρ "i" |-> primR Tint 1$m (Vint i) **
       vp |-> primR Vu64x4 q (Vvec bs) **
       (Forall p : ptr,
          _local ρ "v" |-> primR (Tref Vu64x4) 1$m (Vref vp) -*
          _local ρ "i" |-> primR Tint 1$m (Vint i) -*
          vp |-> primR Vu64x4 q (Vvec bs) -*
          p |-> tptsto_fuzzyR Tulong 1$m (Vint v) -* |> Q (ReturnVal p))
       |-- wp source ρ body Q).
  Proof.
    eexists _, _. split; [reflexivity | split; [reflexivity |]].
    intros Hrty Hi Htv Hraw.
    iIntros "(Hv & Hi & Hvec & HQ)".
    iApply (wp_sseq_return_val ρ _ Q Hrty).
    iIntros (p).
    iApply (wp_read_lval_expr ρ vp q bs i v
              (fun r => p |-> tptsto_fuzzyR Tulong 1$m r -* |> Q (ReturnVal p))
              Hi Htv Hraw).
    iFrame "Hv Hi Hvec".
    iIntros "Hv Hi Hvec Hp".
    iApply ("HQ" with "Hv Hi Hvec Hp").
  Qed.

  (** End-to-end body WP proof for translated [read_const_lval] looked up in [source]. *)
  Example wp_read_const_lval_from_source (ρ : region) (vp : ptr) (q : Qp)
      (bs : list N) (i v : Z) (Q : Kpred) :
    exists f body,
      source.(symbols) !!
        Nglobal (Nfunction function_qualifiers.N "read_const_lval" [Tref (Qconst Vu64x4); Tint]) =
        Some (Ofunction f) /\
      f.(f_body) = Some (Impl body) /\
      (get_return_type ρ = f.(f_return) ->
       (0 <= i < 4)%Z ->
       has_type_prop (σ:=σ) (Vint v) Tulong ->
       raw_bytes_of_val σ Tulong (Vint v)
         (raw_int_byte <$> take 8 (drop (Z.to_nat i * 8) bs)) ->
       _local ρ "v" |-> primR (Tref Vu64x4) 1$m (Vref vp) **
       _local ρ "i" |-> primR Tint 1$m (Vint i) **
       vp |-> primR Vu64x4 q$c (Vvec bs) **
       (Forall p : ptr,
          _local ρ "v" |-> primR (Tref Vu64x4) 1$m (Vref vp) -*
          _local ρ "i" |-> primR Tint 1$m (Vint i) -*
          vp |-> primR Vu64x4 q$c (Vvec bs) -*
          p |-> tptsto_fuzzyR Tulong 1$m (Vint v) -* |> Q (ReturnVal p))
       |-- wp source ρ body Q).
  Proof.
    eexists _, _. split; [reflexivity | split; [reflexivity |]].
    intros Hrty Hi Htv Hraw.
    iIntros "(Hv & Hi & Hvec & HQ)".
    iApply (wp_sseq_return_val ρ _ Q Hrty).
    iIntros (p).
    iApply (wp_read_const_lval_expr ρ vp q bs i v
              (fun r => p |-> tptsto_fuzzyR Tulong 1$m r -* |> Q (ReturnVal p))
              Hi Htv Hraw).
    iFrame "Hv Hi Hvec".
    iIntros "Hv Hi Hvec Hp".
    iApply ("HQ" with "Hv Hi Hvec Hp").
  Qed.

  (** End-to-end body WP proof for translated [read_xval] looked up in [source]. *)
  Example wp_read_xval_from_source (ρ : region) (vp : ptr) (q : cQp.t)
      (bs : list N) (i v : Z) (Q : Kpred) :
    exists f body,
      source.(symbols) !!
        Nglobal (Nfunction function_qualifiers.N "read_xval" [Trv_ref Vu64x4; Tint]) =
        Some (Ofunction f) /\
      f.(f_body) = Some (Impl body) /\
      (get_return_type ρ = f.(f_return) ->
       (0 <= i < 4)%Z ->
       has_type_prop (σ:=σ) (Vint v) Tulong ->
       raw_bytes_of_val σ Tulong (Vint v)
         (raw_int_byte <$> take 8 (drop (Z.to_nat i * 8) bs)) ->
       _local ρ "v" |-> primR (Tref Vu64x4) 1$m (Vref vp) **
       _local ρ "i" |-> primR Tint 1$m (Vint i) **
       vp |-> primR Vu64x4 q (Vvec bs) **
       (Forall p : ptr,
          _local ρ "v" |-> primR (Tref Vu64x4) 1$m (Vref vp) -*
          _local ρ "i" |-> primR Tint 1$m (Vint i) -*
          vp |-> primR Vu64x4 q (Vvec bs) -*
          p |-> tptsto_fuzzyR Tulong 1$m (Vint v) -* |> Q (ReturnVal p))
       |-- wp source ρ body Q).
  Proof.
    eexists _, _. split; [reflexivity | split; [reflexivity |]].
    intros Hrty Hi Htv Hraw.
    iIntros "(Hv & Hi & Hvec & HQ)".
    iApply (wp_sseq_return_val ρ _ Q Hrty).
    iIntros (p).
    iApply (wp_read_xval_expr ρ vp q bs i v
              (fun r => p |-> tptsto_fuzzyR Tulong 1$m r -* |> Q (ReturnVal p))
              Hi Htv Hraw).
    iFrame "Hv Hi Hvec".
    iIntros "Hv Hi Hvec Hp".
    iApply ("HQ" with "Hv Hi Hvec Hp").
  Qed.

  (** End-to-end body WP proof for translated [read_zero_prval] looked up in [source]. *)
  Example wp_read_zero_prval_from_source (ρ : region) (i : Z) (Q : Kpred) :
    exists f body,
      source.(symbols) !!
        Nglobal (Nfunction function_qualifiers.N "read_zero_prval" [Tint]) =
        Some (Ofunction f) /\
      f.(f_body) = Some (Impl body) /\
      (get_return_type ρ = f.(f_return) ->
       (0 <= i < 4)%Z ->
       _local ρ "i" |-> primR Tint 1$m (Vint i) **
       (Forall p : ptr,
          _local ρ "i" |-> primR Tint 1$m (Vint i) -*
          p |-> tptsto_fuzzyR Tulong 1$m (Vint 0) -* |> Q (ReturnVal p))
       |-- wp source ρ body Q).
  Proof.
    eexists _, _. split; [reflexivity | split; [reflexivity |]].
    intros Hrty Hi.
    iIntros "(Hi & HQ)".
    iApply (wp_sseq_return_val ρ _ Q Hrty).
    iIntros (p).
    iApply (wp_read_zero_prval_expr ρ i
              (fun r => p |-> tptsto_fuzzyR Tulong 1$m r -* |> Q (ReturnVal p))
              Hi).
    iFrame "Hi".
    iIntros "Hi Hp".
    iApply ("HQ" with "Hi Hp").
  Qed.

  (** End-to-end body WP proof for translated [write_lval] looked up in [source]. *)
  Example wp_write_lval_from_source (ρ : region) (vp : ptr)
      (bs new_lbs : list N) (i x : Z) (Q : Kpred) :
    exists f body,
      source.(symbols) !!
        Nglobal (Nfunction function_qualifiers.N "write_lval" [Tref Vu64x4; Tint; Tulong]) =
        Some (Ofunction f) /\
      f.(f_body) = Some (Impl body) /\
      ((0 <= i < 4)%Z ->
       has_type_prop (σ:=σ) (Vint x) Tulong ->
       raw_bytes_of_val σ Tulong (Vint x) (raw_int_byte <$> new_lbs) ->
       List.length new_lbs = 8%nat ->
       List.Forall (fun b => (b < 256)%N) new_lbs ->
       let off := (Z.to_nat i * 8)%nat in
       let bs' := take off bs ++ new_lbs ++ drop (off + 8) bs in
       _local ρ "v" |-> primR (Tref Vu64x4) 1$m (Vref vp) **
       _local ρ "i" |-> primR Tint 1$m (Vint i) **
       _local ρ "x" |-> primR Tulong 1$m (Vint x) **
       vp |-> primR Vu64x4 1$m (Vvec bs) **
       (_local ρ "v" |-> primR (Tref Vu64x4) 1$m (Vref vp) -*
        _local ρ "i" |-> primR Tint 1$m (Vint i) -*
        _local ρ "x" |-> primR Tulong 1$m (Vint x) -*
        vp |-> primR Vu64x4 1$m (Vvec bs') -* Q Normal)
       |-- wp source ρ body Q).
  Proof.
    eexists _, _. split; [reflexivity | split; [reflexivity |]].
    intros Hi Htx Hraw Hlen Hbounds off bs'.
    iIntros "(Hv & Hi & Hx & Hvec & HQ)".
    iApply wp_sseq_expr_void.
    iApply (wp_write_lval_expr ρ vp bs new_lbs i x (Q Normal)
              Hi Htx Hraw Hlen Hbounds).
    iFrame "Hv Hi Hx Hvec".
    iIntros "Hv Hi Hx Hvec'".
    iApply ("HQ" with "Hv Hi Hx Hvec'").
  Qed.

  (** End-to-end body WP proof for translated [write_lval_ret] looked up in [source]. *)
  Example wp_write_lval_ret_from_source (ρ : region) (vp : ptr)
      (bs new_lbs : list N) (i x : Z) (Q : Kpred) :
    exists f body,
      source.(symbols) !!
        Nglobal (Nfunction function_qualifiers.N "write_lval_ret" [Tref Vu64x4; Tint; Tulong]) =
        Some (Ofunction f) /\
      f.(f_body) = Some (Impl body) /\
      (get_return_type ρ = f.(f_return) ->
       (0 <= i < 4)%Z ->
       has_type_prop (σ:=σ) (Vint x) Tulong ->
       raw_bytes_of_val σ Tulong (Vint x) (raw_int_byte <$> new_lbs) ->
       List.length new_lbs = 8%nat ->
       List.Forall (fun b => (b < 256)%N) new_lbs ->
       let off := (Z.to_nat i * 8)%nat in
       let bs' := take off bs ++ new_lbs ++ drop (off + 8) bs in
       _local ρ "v" |-> primR (Tref Vu64x4) 1$m (Vref vp) **
       _local ρ "i" |-> primR Tint 1$m (Vint i) **
       _local ρ "x" |-> primR Tulong 1$m (Vint x) **
       vp |-> primR Vu64x4 1$m (Vvec bs) **
       (Forall p : ptr,
          _local ρ "v" |-> primR (Tref Vu64x4) 1$m (Vref vp) -*
          _local ρ "i" |-> primR Tint 1$m (Vint i) -*
          _local ρ "x" |-> primR Tulong 1$m (Vint x) -*
          vp |-> primR Vu64x4 1$m (Vvec bs') -*
          p |-> tptsto_fuzzyR Tulong 1$m (Vint x) -* |> Q (ReturnVal p))
       |-- wp source ρ body Q).
  Proof.
    eexists _, _. split; [reflexivity | split; [reflexivity |]].
    intros Hrty Hi Htx Hraw Hlen Hbounds off bs'.
    iIntros "(Hv & Hi & Hx & Hvec & HQ)".
    iApply (wp_sseq_return_val ρ _ Q Hrty).
    iIntros (p).
    iApply (wp_write_lval_ret_expr ρ vp bs new_lbs i x
              (fun r => p |-> tptsto_fuzzyR Tulong 1$m r -* |> Q (ReturnVal p))
              Hi Htx Hraw Hlen Hbounds).
    iFrame "Hv Hi Hx Hvec".
    iIntros "Hv Hi Hx Hvec' Hp".
    iApply ("HQ" with "Hv Hi Hx Hvec' Hp").
  Qed.
End tests.
