(*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)

(** * A machine memory over the simple model

This file gives a witness for laws of the class [StateInterp] of
[model/opsem/state_interp.v] in the consistency model [SimpleCPP] of
[model/simple_pred.v].

The machine state is [sstate]: the C++ value of each storage location
([s_cells]), the range of each block ([s_blocks]) and the code at each
pointer ([s_code]). [sstate_interp s] owns the authoritative parts of four
ghost maps of the model: the values ([ghost_mem_auth]), the map from storage
locations to addresses ([mem_inj_auth]), the blocks ([blocks_auth]) and the
code ([code_auth]). Its invariant: each location in the [mem_inj] authority
maps to [None]. Thus each cell of this memory is a ghost cell, and a
physical cell ([mem_inj_own p (Some a)]) contradicts [sstate_interp s].

What this file shows (the [StateInterp] law in brackets):

- load ([mem_interp_load]): [sstate_interp_load];
- store ([mem_interp_store]): [sstate_interp_store], [sstate_interp_store_step];
- allocation ([mem_interp_alloc]): [sstate_interp_alloc];
- free ([mem_interp_free]): [sstate_interp_free];
- change of constness ([mem_interp_retag]): [sstate_interp_retag];
- address of a valid pointer ([mem_interp_valid_vaddr]):
  [sstate_interp_valid_vaddr]; it holds without the interpretation;
- valid reference ([mem_interp_ref]): [sstate_interp_ref];
- arrays ([mem_interp_alloc_array] and [mem_interp_claim_array]):
  [sstate_interp_alloc_array], one law for the two steps (see there);
- code ([mem_interp_code_at], [mem_interp_method_at], [mem_interp_ctor_at],
  [mem_interp_dtor_at]): [sstate_interp_code_at] and the three others.

Where the statements differ from the [StateInterp] laws, a comment at the
lemma says why. The allocation lemmas have the premise [strides_agree]: the
table of strides of the model agrees with [σ] on class-free types (see
there).

What this file does not show:

- It is not an instance of [StateInterp]. The development in [model/opsem]
  is built over the axiomatized modules ([PTRS_INTF_AXIOM],
  [Declare Module L]), not over [SimpleCPP].
- It does not use the physical bytes ([heap_own], [vbyte]). [vbyte] is a
  [Parameter] of [SimpleCPP_VIRTUAL] with no update lemma, thus a store to a
  physical cell is not possible in this model.
- [mem_interp_binop]: not shown, because [eval_binop_impure] is an
  abstract predicate of the logic ([logic/operator.v]); this model does not
  define it.
- [mem_interp_derivation]: not shown, because [derivationR] is defined in
  [logic/] over [mdc_path], and the derivation camera of the model
  ([derivationsG]) has no authoritative part; [mdc_path_forget] changes a
  full fragment without an authority. This needs the view camera that the
  comment of [mem_interp_derivation] describes.
- The class-object laws ([mem_interp_alloc_obj], [mem_interp_claim_obj],
  [mem_interp_check_obj], [mem_interp_free_obj], [mem_interp_open_struct],
  [mem_interp_close_struct]): not shown, because [tblockR] is abstract in
  [logic/] and [struct_padding] and [union_padding] are axioms of the model.
- [mem_interp_module]: not shown, because [denoteModule] needs the code and
  the global objects of a translation unit, and this file has no
  initialization of the memory from a translation unit.
- The model axioms [tptsto_live] and [tptsto_same_address_frac] are not
  examined. The allocation law does not give [live_ptr p]: [live_alloc_id]
  is a [Parameter] of the model.

Why the model changed: before this file, the ghost maps had no
authoritative part, and [_at_tptstoR_ghost_update] changed the value of a ghost
cell without the machine memory. With that lemma, no predicate on a memory
can satisfy a load law and hold together with a full ghost cell that has a
defined value. Now [val_update] and [_at_tptstoR_ghost_update] take and give
back the authority [ghost_mem_auth]. *)

Require Import iris.bi.monpred.
Require Import iris.base_logic.lib.iprop.
Require Import iris.base_logic.lib.own.
Require Import skylabs.iris.extra.base_logic.iprop_own.
Require Import skylabs.iris.extra.base_logic.own_instances.
Require Import skylabs.iris.extra.bi.only_provable.
Require Import iris.algebra.auth.
Require Import iris.algebra.gmap.
Require Import skylabs.prelude.base.
Require Import skylabs.prelude.list_numbers.
Require Import skylabs.lang.cpp.syntax.
Require Import skylabs.lang.cpp.semantics.
Require Import skylabs.lang.cpp.semantics.genv.
Require Import skylabs.lang.cpp.semantics.ptrs.
Require Import skylabs.lang.cpp.semantics.types.
Require Import skylabs.lang.cpp.algebra.cfrac.
Require Import skylabs.lang.cpp.logic.mpred.
Require Import skylabs.lang.cpp.model.inductive_pointers_utils.
Require Import skylabs.lang.cpp.model.inductive_pointers.
Require Import skylabs.lang.cpp.model.simple_pred.
Require Import skylabs.iris.extra.proofmode.proofmode.
Import PTRS_IMPL VALUES_DEFS_IMPL SimpleCPP.
Set Default Proof Using "Type*".

(** A concrete memory: the C++ value of each storage location. *)
Definition smem : Type := gmap storage_location val.
(** The contents of the authorities. *)
Definition smem_cells : Type := gmap storage_location (cQp.t * val).
Definition smem_inj : Type := gmap storage_location (option N).
Definition smem_blocks : Type := gmap ptr (Z * Z).
Definition smem_code : Type := gmap ptr (Func + Method + Ctor + Dtor).

(** The machine state. *)
Record sstate : Type := SState
  { s_cells : smem ; s_blocks : smem_blocks ; s_code : smem_code }.
Definition with_cells (s : sstate) (m : smem) : sstate :=
  SState m (s_blocks s) (s_code s).

(** A load of [p] gives the value [v]. *)
Definition smem_load (m : smem) (p : ptr) (v : val) : Prop :=
  m !! storage_key p = Some v.

(** A store of [v] to [p] gives the memory [m']. *)
Definition smem_store (m : smem) (p : ptr) (v : val) (m' : smem) : Prop :=
  is_Some (m !! storage_key p) /\ m' = <[storage_key p := v]> m.

(** A free of [p] gives the state [s']. *)
Definition sstate_free (s : sstate) (p : ptr) (s' : sstate) : Prop :=
  is_Some (s_cells s !! storage_key p) /\
  s' = with_cells s (delete (storage_key p) (s_cells s)).

(** A change of constness of [p] gives the state [s']. The constness is
    ghost state only, thus the machine state does not change. *)
Definition sstate_retag (s : sstate) (p : ptr) (s' : sstate) : Prop :=
  is_Some (s_cells s !! storage_key p) /\ s' = s.

(** The code object of an entry of the code map. *)
Definition code_obj (x : Func + Method + Ctor + Dtor) : ObjValue :=
  match x with
  | inl (inl (inl f)) => Ofunction f
  | inl (inl (inr m)) => Omethod m
  | inl (inr c) => Oconstructor c
  | inr d => Odestructor d
  end.
Definition sstate_code (s : sstate) (p : ptr) (o : ObjValue) : Prop :=
  exists x, s_code s !! p = Some x /\ code_obj x = o.

(** The number of the allocation id of a key; [0] if there is none. *)
Definition aid_num (oaid : option alloc_id) : N :=
  match oaid with Some aid => alloc_id_car aid | None => 0%N end.
Definition key_aid_num (k : storage_location) : N :=
  match k with
  | inl (root, _) => aid_num (root_ptr_alloc_id root)
  | inr p => aid_num (ptr_alloc_id p)
  end.

Section with_cpp.
  Context {thread_info : biIndex} {Σ : gFunctors}
    {Hlogic : SimpleCPP.cpp_logic thread_info Σ}.
  #[local] Existing Instance Hlogic.
  Context {σ : genv}.

  (** The state interpretation. *)
  Definition sstate_interp (s : sstate) : mpred :=
    ∃ (mv : smem_cells) (mi : smem_inj),
      ghost_mem_auth mv ∗ mem_inj_auth mi ∗ blocks_auth (s_blocks s) ∗
      code_auth (s_code s) ∗
      ⌜s_cells s = snd <$> mv⌝ ∗ ⌜map_Forall (λ _ oa, oa = None) mi⌝.

  (** A valid reference in the state: the pointer is not null, it is
      aligned for [ty], and its offset path is valid in a block of the
      state (strictly valid, unless [ty] is an array of size zero).
      The relaxed clause uses [path_valid] for some table of strides [st]:
      a past-the-end pointer can be outside of its block
      ([past_end_valid]), thus [raw_path_valid] does not hold for it. The
      strides are ghost state of the model, not machine state; thus the
      clause only says that such a table exists. *)
  Definition sstate_ref (s : sstate) (ty : type) (p : ptr) : Prop :=
    p <> nullptr /\ aligned_ptr_ty ty p /\
    exists root off l h, p = offset_ptr root off /\
      s_blocks s !! lift_root_ptr root = Some (l, h) /\
      (exists st, path_valid st pred.Relaxed root l h (proj1_sig off)) /\
      (zero_sized_array ty = false -> raw_path_valid pred.Strict root l h (proj1_sig off)).

  (** ** Agreement of a fragment with its authority *)

  Lemma ghost_mem_auth_lookup mv p q v :
    ghost_mem_auth mv ∗ val_ p v q ⊢
    ⌜(exists q', mv !! storage_key p = Some (q', v))⌝.
  Proof.
    rewrite /val_ /ghost_mem_own /ghost_mem_auth -own_op own_valid
      internal_cmra_valid_discrete.
    iIntros "%Hv". iPureIntro.
    apply auth_both_valid_discrete in Hv as [Hinc Hval].
    apply singleton_included_l in Hinc as [x [Hx Hincl]].
    rewrite lookup_fmap in Hx.
    destruct (mv !! storage_key p) as [[q' v']|] eqn:E; last by inversion Hx.
    exists q'. simpl in Hx. apply (inj Some) in Hx.
    have Hvx : ✓ x.
    { rewrite -Hx. have := Hval (storage_key p). by rewrite lookup_fmap E. }
    have Hag := CFracAgreement.cfrac_value_included q v x Hvx Hincl.
    rewrite -Hx /= in Hag. apply (inj to_agree) in Hag.
    by have -> : v = v' by exact Hag.
  Qed.

  Lemma mem_inj_auth_lookup mi p oa :
    mem_inj_auth mi ∗ mem_inj_own p oa ⊢ ⌜mi !! storage_key p = Some oa⌝.
  Proof.
    rewrite /mem_inj_own /mem_inj_auth -own_op own_valid
      internal_cmra_valid_discrete.
    iIntros "%Hv". iPureIntro.
    apply auth_both_valid_discrete in Hv as [Hinc Hval].
    apply (singleton_included_l (A:=agreeR (leibnizO (option N)))) in Hinc as [x [Hx Hincl]].
    rewrite lookup_fmap in Hx.
    destruct (mi !! storage_key p) as [oa'|] eqn:E; rewrite E /= in Hx;
      last by inversion Hx.
    apply (inj Some) in Hx. rewrite -Hx in Hincl.
    apply Some_included in Hincl as [Hincl|Hincl].
    - apply (inj to_agree) in Hincl. by have -> : oa = oa' by exact Hincl.
    - apply (to_agree_included (A:=leibnizO (option N))) in Hincl. by have -> : oa = oa' by exact Hincl.
  Qed.

  Lemma blocks_auth_lookup mb p l h :
    blocks_auth mb ∗ blocks_own p l h ⊢ ⌜mb !! p = Some (l, h)⌝.
  Proof.
    rewrite /blocks_own /blocks_auth -own_op own_valid
      internal_cmra_valid_discrete.
    iIntros "%Hv". iPureIntro.
    apply auth_both_valid_discrete in Hv as [Hinc Hval].
    apply (singleton_included_l (A:=agreeR (leibnizO (Z * Z)))) in Hinc as [x [Hx Hincl]].
    rewrite lookup_fmap in Hx.
    destruct (mb !! p) as [r|] eqn:E; rewrite E /= in Hx; last by inversion Hx.
    apply (inj Some) in Hx. rewrite -Hx in Hincl.
    apply Some_included in Hincl as [Hincl|Hincl].
    - apply (inj to_agree) in Hincl. by have -> : (l, h) = r by exact Hincl.
    - apply (to_agree_included (A:=leibnizO (Z * Z))) in Hincl.
      by have -> : (l, h) = r by exact Hincl.
  Qed.

  Lemma code_auth_lookup mc p x :
    code_auth mc ∗ _code_own p x ⊢ ⌜mc !! p = Some x⌝.
  Proof.
    rewrite /_code_own /code_auth -own_op own_valid
      internal_cmra_valid_discrete.
    iIntros "%Hv". iPureIntro.
    apply auth_both_valid_discrete in Hv as [Hinc Hval].
    apply (singleton_included_l
      (A:=agreeR (leibnizO (Func + Method + Ctor + Dtor)))) in Hinc as [y [Hy Hincl]].
    rewrite lookup_fmap in Hy.
    destruct (mc !! p) as [r|] eqn:E; rewrite E /= in Hy; last by inversion Hy.
    apply (inj Some) in Hy. rewrite -Hy in Hincl.
    apply Some_included in Hincl as [Hincl|Hincl].
    - apply (inj to_agree) in Hincl. by have -> : x = r by exact Hincl.
    - apply (to_agree_included (A:=leibnizO (Func + Method + Ctor + Dtor))) in Hincl.
      by have -> : x = r by exact Hincl.
  Qed.

  (** A full ghost cell changes its constness together with the
      authority. *)
  Lemma ghost_mem_auth_retag mv p v c c' :
    ghost_mem_auth mv ∗ val_ p v (cQp.mk c 1) ⊢
    |==> ghost_mem_auth (<[storage_key p := (cQp.mk c' 1, v)]> mv) ∗
         val_ p v (cQp.mk c' 1).
  Proof.
    rewrite /val_ /ghost_mem_own /ghost_mem_auth -!own_op.
    apply own_update, auth_update. rewrite fmap_insert /=.
    apply singleton_local_update_any => x _.
    by apply exclusive_local_update.
  Qed.

  (** In [sstate_interp], each cell is a ghost cell. *)
  Lemma sstate_interp_ghost_cell s p oa :
    sstate_interp s ∗ mem_inj_own p oa ⊢ ⌜oa = None⌝.
  Proof.
    iIntros "[I M]". iDestruct "I" as (mv mi) "(_ & I & _ & _ & _ & %Hnone)".
    iDestruct (mem_inj_auth_lookup with "[$I $M]") as %Hoa.
    iPureIntro. exact (Hnone _ _ Hoa).
  Qed.

  (** ** Load *)

  Lemma sstate_interp_load s ty q (p : ptr) v :
    sstate_interp s ⊢ p |-> tptstoR ty q v -∗ ⌜smem_load (s_cells s) p v⌝.
  Proof.
    iDestruct 1 as (mv mi) "(A & I & _ & _ & %Hm & %Hnone)". iIntros "T".
    iDestruct (_at_tptstoR_view with "T") as (oa) "[M E]".
    iDestruct (mem_inj_auth_lookup with "[$I $M]") as %Hoa.
    rewrite (Hnone _ _ Hoa).
    iDestruct (ghost_mem_auth_lookup with "[$A $E]") as %[q' Hq'].
    iPureIntro. by rewrite /smem_load Hm lookup_fmap Hq'.
  Qed.

  Lemma sstate_interp_load_keep s ty q (p : ptr) v :
    sstate_interp s ∗ p |-> tptstoR ty q v ⊢
    ⌜smem_load (s_cells s) p v⌝ ∗ sstate_interp s ∗ p |-> tptstoR ty q v.
  Proof.
    iIntros "H".
    iDestruct (bi.and_intro _ _ _
      (bi.wand_elim_l' _ _ _ (sstate_interp_load s ty q p v)) (reflexivity _)
      with "H") as "[%Hl H]".
    by iFrame.
  Qed.

  (** ** Store *)

  (** A store needs the full mutable cell and gives a cell with the
      constness [c]. The law [mem_interp_store] has the form
      "a step exists, and each step is safe"; here the step is
      deterministic ([sstate_interp_store_step]), thus the law gives the
      new state directly. *)
  Lemma sstate_interp_store s ty (p : ptr) v0 v c :
    sstate_interp s ⊢ p |-> tptstoR ty 1$m v0 -∗ has_type_or_undef v ty -∗
    |==> sstate_interp (with_cells s (<[storage_key p := v]> (s_cells s))) ∗
         p |-> tptstoR ty (cQp.mk c 1) v.
  Proof.
    iDestruct 1 as (mv mi) "(A & I & B & C & %Hm & %Hnone)". iIntros "T Hv".
    iAssert (mem_inj_own p None) as "#M".
    { iDestruct (_at_tptstoR_view with "T") as (oa) "[#M _]".
      iDestruct (mem_inj_auth_lookup with "[$I $M]") as %Hoa.
      by rewrite (Hnone _ _ Hoa). }
    iMod (_at_tptstoR_ghost_update ty p v0 v c mv with "[$A $T $Hv $M]") as "[A $]".
    iModIntro. iExists _, mi. iFrame. iPureIntro. split; last done.
    by rewrite /= fmap_insert Hm.
  Qed.

  (** The machine store step exists for each cell that the program owns. *)
  Lemma sstate_interp_store_step s ty q (p : ptr) v0 v :
    sstate_interp s ⊢ p |-> tptstoR ty q v0 -∗
    ⌜smem_store (s_cells s) p v (<[storage_key p := v]> (s_cells s))⌝.
  Proof.
    iIntros "I T". iDestruct (sstate_interp_load with "I T") as %Hl.
    iPureIntro. split; last done. by exists v0.
  Qed.

  (** ** Free *)

  Lemma ghost_mem_auth_delete mv p v c :
    ghost_mem_auth mv ∗ val_ p v (cQp.mk c 1) ⊢
    |==> ghost_mem_auth (delete (storage_key p) mv).
  Proof.
    rewrite /val_ /ghost_mem_own /ghost_mem_auth -own_op.
    apply own_update. rewrite fmap_delete.
    apply auth_update_dealloc, delete_singleton_local_update. apply _.
  Qed.

  (** Free ([mem_interp_free]) removes the cell from the memory. The
      [mem_inj] and the block entries stay: their fragments are persistent.
      The statement has the form of the law. *)
  Lemma sstate_interp_free s ty c (p : ptr) v :
    sstate_interp s -∗ p |-> tptstoR ty (cQp.mk c 1) v -∗
    ⌜exists s', sstate_free s p s'⌝ ∗
    (∀ s', ⌜sstate_free s p s'⌝ ==∗ sstate_interp s').
  Proof.
    iIntros "I T".
    iDestruct (sstate_interp_load_keep s ty _ p v with "[$I $T]") as "(%Hl & I & T)".
    iSplit; first (iPureIntro; eexists; split; [by exists v|done]).
    iIntros (s' [_ ->]).
    iDestruct "I" as (mv mi) "(A & I & B & C & %Hm & %Hnone)".
    iDestruct (_at_tptstoR_view with "T") as (oa) "[M E]".
    iDestruct (mem_inj_auth_lookup with "[$I $M]") as %Hoa.
    rewrite (Hnone _ _ Hoa).
    iMod (ghost_mem_auth_delete with "[$A $E]") as "A".
    iModIntro. iExists _, mi. iFrame. iPureIntro. split; last done.
    by rewrite /= fmap_delete Hm.
  Qed.

  (** ** Change of constness *)

  (** The law [mem_interp_retag], with the same form. *)
  Lemma sstate_interp_retag s ty c c' (p : ptr) v :
    sstate_interp s -∗ p |-> tptstoR ty (cQp.mk c 1) v -∗
    ⌜exists s', sstate_retag s p s'⌝ ∗
    (∀ s', ⌜sstate_retag s p s'⌝ ==∗ sstate_interp s' ∗ p |-> tptstoR ty (cQp.mk c' 1) v).
  Proof.
    iIntros "I T".
    iDestruct (sstate_interp_load_keep s ty _ p v with "[$I $T]") as "(%Hl & I & T)".
    iSplit; first (iPureIntro; eexists; split; [by exists v|done]).
    iIntros (s' [_ ->]).
    iEval (rewrite /tptstoR _at_as_Rep) in "T".
    iDestruct "T" as (Hnn Hheap) "(#Ty & #Hv & %oa & #M & E)".
    iDestruct "I" as (mv mi) "(A & I & B & C & %Hm & %Hnone)".
    iDestruct (mem_inj_auth_lookup with "[$I $M]") as %Hoa.
    rewrite (Hnone _ _ Hoa).
    iMod (ghost_mem_auth_retag mv p v c c' with "[A E]") as "[A V]"; first by iFrame.
    iModIntro. iSplitR "V".
    - iExists _, mi. iFrame. iPureIntro. split; last done.
      by rewrite fmap_insert /= -Hm insert_id.
    - iApply _at_tptstoR_ghost_intro; first exact Hheap. iFrame "Ty M V Hv".
  Qed.

  (** ** Addresses and references *)

  (** The law [mem_interp_valid_vaddr]. In this model it holds without the
      state interpretation ([_valid_ptr_vaddr]). *)
  Lemma sstate_interp_valid_vaddr s p :
    sstate_interp s -∗ _valid_ptr pred.Relaxed p -∗ ⌜is_Some (ptr_vaddr p)⌝.
  Proof.
    iIntros "_ V". by iDestruct (_valid_ptr_vaddr (resolve:=σ) with "V") as %H.
  Qed.

  (** The law [mem_interp_ref]. *)
  Lemma sstate_interp_ref s ty p :
    sstate_interp s -∗ reference_to ty p -∗ ⌜sstate_ref s ty p⌝.
  Proof.
    iDestruct 1 as (mv mi) "(_ & _ & B & _ & _ & _)".
    iIntros "(%Hal & %Hnn & V & S)".
    rewrite /_valid_ptr. iDestruct "V" as "[[%Hnull _]|V]"; first done.
    destruct p as [|root off]; first by iDestruct "V" as %[].
    iDestruct "V" as (l h) "(Bo & _ & %Hpath)".
    iDestruct (blocks_auth_lookup with "[$B $Bo]") as %Hb.
    iAssert ⌜zero_sized_array ty = false ->
      raw_path_valid pred.Strict root l h (proj1_sig off)⌝%I as %Hs.
    { destruct (zero_sized_array ty); first by iPureIntro.
      iDestruct "S" as "[[_ %Hbad]|S]"; first discriminate.
      iDestruct "S" as (l' h') "(Bo' & _ & %Hp')".
      iDestruct (blocks_own_range_agree with "[$Bo $Bo']") as %E.
      injection E as <- <-. iPureIntro. by apply path_valid_strict in Hp' as [_ ?]. }
    iPureIntro. split; first done. split; first done.
    exists root, off, l, h. split_and!; [done|done| |done]. by eexists.
  Qed.

  (** ** Code *)

  (** The laws [mem_interp_code_at] and the three others. The model closes
      the code assertions under [ObjValue_ler] (the definition of
      [code_at]), thus the code in the state is only greater than or equal
      to the code of the assertion, as in the law. The premise
      [f_body <> None] of the law is not necessary here. The relation
      [sstate_code] depends on the state, but no law changes [s_code]. *)
  Lemma sstate_interp_code_at s f (p : ptr) :
    sstate_interp s -∗ p |-> func_atR f -∗
    ⌜exists o, sstate_code s p o /\ ObjValue_ler (Ofunction f) o⌝.
  Proof.
    iDestruct 1 as (mv mi) "(_ & _ & _ & C & _ & _)".
    rewrite /func_atR _at_as_Rep.
    iDestruct 1 as (f' Hler) "Co". rewrite /code_own. iDestruct "Co" as "[_ Co]".
    iDestruct (code_auth_lookup with "[$C $Co]") as %Hc.
    iPureIntro. eexists; split; last exact Hler. by eexists.
  Qed.
  Lemma sstate_interp_method_at s f (p : ptr) :
    sstate_interp s -∗ p |-> method_atR f -∗
    ⌜exists o, sstate_code s p o /\ ObjValue_ler (Omethod f) o⌝.
  Proof.
    iDestruct 1 as (mv mi) "(_ & _ & _ & C & _ & _)".
    rewrite /method_atR _at_as_Rep.
    iDestruct 1 as (f' Hler) "Co". rewrite /code_own. iDestruct "Co" as "[_ Co]".
    iDestruct (code_auth_lookup with "[$C $Co]") as %Hc.
    iPureIntro. eexists; split; last exact Hler. by eexists.
  Qed.
  Lemma sstate_interp_ctor_at s f (p : ptr) :
    sstate_interp s -∗ p |-> ctor_atR f -∗
    ⌜exists o, sstate_code s p o /\ ObjValue_ler (Oconstructor f) o⌝.
  Proof.
    iDestruct 1 as (mv mi) "(_ & _ & _ & C & _ & _)".
    rewrite /ctor_atR _at_as_Rep.
    iDestruct 1 as (f' Hler) "Co". rewrite /code_own. iDestruct "Co" as "[_ Co]".
    iDestruct (code_auth_lookup with "[$C $Co]") as %Hc.
    iPureIntro. eexists; split; last exact Hler. by eexists.
  Qed.
  Lemma sstate_interp_dtor_at s f (p : ptr) :
    sstate_interp s -∗ p |-> dtor_atR f -∗
    ⌜exists o, sstate_code s p o /\ ObjValue_ler (Odestructor f) o⌝.
  Proof.
    iDestruct 1 as (mv mi) "(_ & _ & _ & C & _ & _)".
    rewrite /dtor_atR _at_as_Rep.
    iDestruct 1 as (f' Hler) "Co". rewrite /code_own. iDestruct "Co" as "[_ Co]".
    iDestruct (code_auth_lookup with "[$C $Co]") as %Hc.
    iPureIntro. eexists; split; last exact Hler. by eexists.
  Qed.

  (** ** Allocation *)

  Lemma blocks_auth_alloc mb p l h :
    mb !! p = None ->
    blocks_auth mb ⊢ |==> blocks_auth (<[p := (l, h)]> mb) ∗ blocks_own p l h.
  Proof.
    intros Hp. rewrite /blocks_auth /blocks_own -own_op.
    apply own_update, auth_update_alloc. rewrite fmap_insert.
    apply (alloc_singleton_local_update (A:=agreeR (leibnizO (Z * Z))));
      [by rewrite lookup_fmap Hp|done].
  Qed.

  Lemma mem_inj_auth_alloc mi p oa :
    mi !! storage_key p = None ->
    mem_inj_auth mi ⊢
    |==> mem_inj_auth (<[storage_key p := oa]> mi) ∗ mem_inj_own p oa.
  Proof.
    intros Hp. rewrite /mem_inj_auth /mem_inj_own -own_op.
    apply own_update, auth_update_alloc. rewrite fmap_insert.
    apply (alloc_singleton_local_update (A:=agreeR (leibnizO (option N))));
      [by rewrite lookup_fmap Hp|done].
  Qed.

  Lemma ghost_mem_auth_alloc mv p v :
    mv !! storage_key p = None ->
    ghost_mem_auth mv ⊢
    |==> ghost_mem_auth (<[storage_key p := (1$m%cQp, v)]> mv) ∗ val_ p v 1$m.
  Proof.
    intros Hp. rewrite /ghost_mem_auth /val_ /ghost_mem_own -own_op.
    apply own_update, auth_update_alloc. rewrite fmap_insert.
    apply alloc_singleton_local_update; [by rewrite lookup_fmap Hp|done].
  Qed.

  (** *** Strides of the allocated types

      [type_ptr] records that the stride of each subobject type is its size
      in [σ] ([subobjs_ok]). The model has one table of strides for the whole
      program ([cpp_ghost.(strides)]: "one layout for the whole program"),
      and it is ghost state that no update changes. Thus an allocation can
      give [type_ptr] only if this table agrees with [σ] on the allocated
      types. The allocation laws allocate only heap types and arrays of
      them; their subobjects are class-free ([class_free_type]). Thus this
      file uses the agreement on class-free types only. It is a premise of
      each lemma that needs it, not a theorem: the model does not relate
      [cpp_ghost] to a [genv]. *)
  Definition strides_agree : Prop :=
    forall ty, class_free_type ty -> cpp_ghost.(strides) ty = size_of σ ty.

  Lemma class_free_type_drop ty :
    class_free_type (drop_qualifiers ty) = class_free_type ty.
  Proof. induction ty; cbn; auto. Qed.

  Lemma value_type_class_free ty : is_value_type ty -> class_free_type ty.
  Proof.
    rewrite -class_free_type_drop /is_value_type.
    case: (drop_qualifiers ty) => //= _ t.
    rewrite -class_free_type_drop. by case: (drop_qualifiers t).
  Qed.

  Lemma heap_type_class_free ty : is_heap_type ty -> class_free_type ty.
  Proof.
    rewrite /is_heap_type => /Is_true_eq_true H.
    apply andb_prop in H as [_ H]. apply orb_prop in H as [H|H].
    - apply value_type_class_free. by rewrite H.
    - destruct ty; by [|rewrite H].
  Qed.

  Section family.
    #[local] Open Scope Z_scope.
    (** A strictly valid family of subscripts ([offset_subscript_decompose]):
        member [k >= 0] is strictly valid when it is inside the block. *)
    Lemma family_strict_extend st root (l h : Z) (prefix : raw_offset) T (n d : Z) (sz : N)
        (k zq : Z) :
      st T = Some sz -> (0 <= k)%Z ->
      eval_raw_offset (prefix ++ raw_offset_collapse [(o_sub_ T (n+0), d + Z.of_N sz * 0)])
        = Some zq ->
      (zq + Z.of_N sz * k < h)%Z ->
      path_valid st pred.Strict root l h
        (prefix ++ raw_offset_collapse [(o_sub_ T (n+0), d + Z.of_N sz * 0)]) ->
      path_valid st pred.Strict root l h
        (prefix ++ raw_offset_collapse [(o_sub_ T (n+k), d + Z.of_N sz * k)]).
    Proof.
      intros Hst Hk Hzq Hlt H0.
      have [Hu0 Hr0] := proj1 (path_valid_strict _ _ _ _ _) H0.
      destruct (family_seg_uniform st prefix T n d sz 0 Hu0) as [Hpu Hc0].
      have Hd : d = (n * Z.of_N sz)%Z.
      { destruct Hc0 as [[??]|(s' & Hs & E)]; first nia.
        rewrite Hst in Hs. injection Hs as <-. nia. }
      have Hpre : raw_path_valid pred.Strict root l h prefix.
      { move: Hr0. rewrite family_tail. case_decide; first done.
        intros Hr. apply (raw_path_valid_strict_prefix pred.Strict root l h prefix
          [(o_sub_ T (n+0), d + Z.of_N sz * 0)]); [done|exact Hr]. }
      destruct (raw_path_valid_end _ _ _ _ _ Hr0) as (z0 & va0 & Ez0 & A0 & N0 & R0).
      rewrite Hzq in Ez0. injection Ez0 as <-.
      destruct R0 as [R0|[Hbad _]]; last discriminate.
      rewrite eval_subscript_collapse in Hzq.
      destruct (eval_raw_offset prefix) as [zp|] eqn:Ep; last done.
      injection Hzq as Hzq.
      rewrite fold_subscript_collapse in A0.
      destruct (address_sums.fold_offset_vaddr_increase_tail (snd <$> prefix) (root_ptr_vaddr root)
        (d + Z.of_N sz * 0) (d + Z.of_N sz * k) va0 ltac:(nia) A0) as (vak & Ak & Ek).
      rewrite -(fold_subscript_collapse prefix T (n+k) (d + Z.of_N sz * k)) in Ak.
      apply path_valid_strict. rewrite family_tail. rewrite family_tail in Ak.
      case_decide as Hc.
      - split; first done. exact Hpre.
      - split.
        { apply path_uniform_app. split; first done.
          constructor; last constructor. exists sz. split; first done. nia. }
        apply (raw_path_valid_snoc _ root l h prefix _ (zp + (d + Z.of_N sz * k)) vak Hpre).
        + rewrite eval_raw_offset_app Ep. cbn. f_equal. lia.
        + exact Ak.
        + lia.
        + left. lia.
    Qed.
  End family.

  (** Member [k] of the subscripts of a strictly valid pointer is strictly
      valid when it is inside the block of the pointer. *)
  Lemma strict_valid_sub_in_block root off l h ty sz (k zq : Z) :
    size_of σ ty = Some sz -> cpp_ghost.(strides) (sub_type ty) = Some sz ->
    (0 <= k)%Z -> eval_offset σ off = Some zq -> (zq + Z.of_N sz * k < h)%Z ->
    blocks_own (lift_root_ptr root) l h ⊢
    _valid_ptr pred.Strict (offset_ptr root off) -∗
    _valid_ptr pred.Strict ((offset_ptr root off : ptr) ,, o_sub σ ty k).
  Proof.
    intros Hsz Hst Hk Hzq Hlt. iIntros "#B V".
    rewrite /_valid_ptr.
    iDestruct "V" as "[[_ %Hbad]|V]"; first discriminate.
    iDestruct "V" as (l' h') "(B' & %Haid & %Hpath)".
    iDestruct (blocks_own_range_agree with "[$B' $B]") as %E.
    injection E as -> ->.
    iRight. rewrite _dot.unlock /DOT_dot /=.
    iExists l, h. iFrame "B". iSplit; first done.
    iPureIntro.
    destruct (offset_subscript_decompose σ off ty sz ltac:(by eexists) Hsz)
      as (prefix & n & d & _ & _ & _ & E).
    have Ezero := E 0%Z.
    have Eid : off ,, o_id = off.
    { rewrite _dot.unlock /DOT_dot. apply __o_dot_id. }
    rewrite (o_sub_0 σ ty (ex_intro _ sz Hsz)) Eid in Ezero.
    have Ek := E k.
    rewrite _dot.unlock /DOT_dot /= in Ek.
    rewrite Ek. rewrite Ezero in Hpath.
    rewrite /eval_offset Ezero in Hzq.
    exact (family_strict_extend _ root l h prefix _ n d sz k zq Hst Hk Hzq Hlt Hpath).
  Qed.

  (** Each subobject of a class-free object inside a block is strictly
      valid. The block must have one more byte than the object
      ([zq + sz < h]): then also the start of an object of size [0] is
      inside the block. *)
  Lemma subobj_strict_valid (Hagree : strides_agree) T o ty' :
    subobj σ T o ty' ->
    forall root off l h sz zq,
    class_free_type T -> size_of σ T = Some sz ->
    eval_offset σ off = Some zq -> (zq + Z.of_N sz < h)%Z ->
    blocks_own (lift_root_ptr root) l h ⊢
    _valid_ptr pred.Strict (offset_ptr root off) -∗
    _valid_ptr pred.Strict ((offset_ptr root off : ptr) ,, o) ∗
    only_provable (cpp_ghost.(strides) ty' = size_of σ ty').
  Proof.
    induction 1 as [ty|ety n i o ty' Hi Hsub IH|cls b o ty' Hder Hsub IH|ty sz' i Hcf Hsz' Hi];
      intros root off l h sz zq Hcf0 Hsz Hzq Hlt; iIntros "#B #V".
    - rewrite offset_ptr_id. iFrame "V". iPureIntro. by apply Hagree.
    - simpl in Hcf0.
      destruct (proj1 (size_of_array_shatter ety n sz) Hsz) as (esz & -> & Hes & _).
      have Hst : cpp_ghost.(strides) (sub_type ety) = Some esz.
      { rewrite Hagree; last by rewrite class_free_type_sub_type.
        by rewrite size_of_sub_type. }
      iDestruct (strict_valid_sub_in_block root off l h ety esz (Z.of_N i) zq Hes Hst
        ltac:(lia) Hzq ltac:(nia) with "B V") as "#V'".
      rewrite offset_ptr_dot.
      have Eoff : (offset_ptr root off : ptr) ,, o_sub σ ety (Z.of_N i) =
        offset_ptr root (off ,, o_sub σ ety (Z.of_N i)).
      { by rewrite _dot.unlock /DOT_dot. }
      iAssert (_valid_ptr pred.Strict (offset_ptr root (off ,, o_sub σ ety (Z.of_N i))))
        as "#V''".
      { by rewrite -Eoff. }
      have Hcf' : class_free_type (sub_type ety) by rewrite class_free_type_sub_type.
      have Hes' : size_of σ (sub_type ety) = Some esz by rewrite size_of_sub_type.
      have Hz' := eval_offset_dot σ off _ _ _ Hzq (eval_o_sub' σ ety (Z.of_N i) esz Hes).
      have Hlt' : (zq + Z.of_N esz * Z.of_N i + Z.of_N esz < h)%Z.
      { have : (Z.of_N i + 1 <= Z.of_N n)%Z by lia. rewrite N2Z.inj_mul in Hlt. nia. }
      rewrite Eoff.
      iApply (IH root (off ,, o_sub σ ety (Z.of_N i)) l h esz _ Hcf' Hes' Hz'
        Hlt' with "B V''").
    - done.
    - have Hb : size_of σ Tbyte = Some 1%N by done.
      have Hst : cpp_ghost.(strides) (sub_type Tbyte) = Some 1%N by rewrite Hagree.
      rewrite Hsz in Hsz'. injection Hsz' as <-.
      iSplit.
      + iApply (strict_valid_sub_in_block root off l h Tbyte 1 (Z.of_N i) zq Hb Hst
          ltac:(lia) Hzq ltac:(lia) with "B V").
      + iPureIntro. by rewrite Hagree.
  Qed.

  (** A block [[0, sz + 1)] at an address [al] that is aligned for [ty]
      gives [type_ptr ty] for its start, if [ty] is class-free. The block
      has one more byte than [ty], thus also an object of size [0] has a
      strictly valid start. *)
  Lemma alloc_type_ptr (Hagree : strides_agree) aid al ty sz :
    class_free_type ty ->
    aid <> null_alloc_id -> size_of σ ty = Some sz ->
    align_of ty = Some al -> al <> 0%N ->
    blocks_own (alloc_ptr aid al) 0 (Z.of_N sz + 1) ⊢ type_ptr ty (alloc_ptr aid al).
  Proof.
    intros Hcf Haid Hsz Hal Hnz. iIntros "#B". rewrite /type_ptr.
    iSplit.
    { iPureIntro. intros E. apply (f_equal ptr_alloc_id) in E.
      simpl in E. injection E as E. contradiction. }
    iSplit.
    { iPureIntro. exists al. split; first done. left. exists al.
      split; [done|apply N.divide_refl]. }
    iSplit; first (iPureIntro; by exists sz).
    have Hroot : raw_path_valid pred.Strict (alloc_ptr_ aid al) 0 (Z.of_N sz + 1) [].
    { apply (raw_path_valid_nil _ _ _ _ al); try done. left; lia. }
    iAssert (_valid_ptr pred.Strict (alloc_ptr aid al)) as "#V".
    { rewrite /_valid_ptr /=. iRight. iExists 0%Z, (Z.of_N sz + 1)%Z. iFrame "B".
      iSplit; first (iPureIntro; exists aid; split; done).
      iPureIntro. split; [constructor|by left]. }
    iFrame "V". iIntros "!>" (o ty' Hsub).
    have Hcf' : class_free_type (sub_type ty) by rewrite class_free_type_sub_type.
    have Hsz' : size_of σ (sub_type ty) = Some sz by rewrite size_of_sub_type.
    iDestruct (subobj_strict_valid Hagree _ _ _ Hsub (alloc_ptr_ aid al) o_id 0
      (Z.of_N sz + 1) sz 0 Hcf' Hsz' ltac:(done) ltac:(lia) with "B V") as "H".
    iExact "H".
  Qed.

  (** Allocation of an uninitialized object of a heap type [ty] with a
      size ([mem_interp_alloc]). The new object has a fresh allocation id,
      a fresh location in each authority, and an address that is aligned
      for [ty]. The law has a relation [mem_alloc]; here the new state is
      given with an existential pointer. The premise [strides_agree] is
      necessary for [type_ptr] (see there). *)
  Lemma sstate_interp_alloc (Hagree : strides_agree) s ty sz :
    is_heap_type ty -> size_of σ ty = Some sz ->
    sstate_interp s ⊢
    |==> ∃ p, ⌜s_cells s !! storage_key p = None⌝ ∗
      sstate_interp (SState (<[storage_key p := Vundef]> (s_cells s))
        (<[p := (0%Z, (Z.of_N sz + 1)%Z)]> (s_blocks s)) (s_code s)) ∗
      p |-> tptstoR ty 1$m Vundef.
  Proof.
    intros Hheap Hsz. iDestruct 1 as (mv mi) "(A & I & B & C & %Hm & %Hnone)".
    destruct (align_of_size_of_some ty sz Hsz) as (al & Hal & Hnz).
    set used : gset N := {[0%N]} ∪ set_map key_aid_num (dom mv) ∪
      set_map key_aid_num (dom mi) ∪
      set_map (λ p, aid_num (ptr_alloc_id p)) (dom (s_blocks s)).
    set n := fresh used.
    have Hn : n ∉ used by apply is_fresh.
    set p := alloc_ptr (MkAllocId n) al.
    have Hkey : storage_key p = inl (alloc_ptr_ (MkAllocId n) al, 0%Z) by done.
    have Haid : MkAllocId n <> null_alloc_id.
    { intros E. apply Hn. apply (f_equal alloc_id_car) in E.
      have -> : n = 0%N by exact E. set_solver. }
    have Hv : mv !! storage_key p = None.
    { apply not_elem_of_dom. intros Hin. apply Hn. rewrite Hkey in Hin.
      apply elem_of_union_l, elem_of_union_l, elem_of_union_r, elem_of_map.
      by exists (inl (alloc_ptr_ (MkAllocId n) al, 0%Z)). }
    have Hi : mi !! storage_key p = None.
    { apply not_elem_of_dom. intros Hin. apply Hn. rewrite Hkey in Hin.
      apply elem_of_union_l, elem_of_union_r, elem_of_map.
      by exists (inl (alloc_ptr_ (MkAllocId n) al, 0%Z)). }
    have Hb : s_blocks s !! p = None.
    { apply not_elem_of_dom. intros Hin. apply Hn.
      apply elem_of_union_r, elem_of_map. by exists p. }
    iMod (blocks_auth_alloc _ p 0 (Z.of_N sz + 1) Hb with "B") as "[B #Bo]".
    iMod (mem_inj_auth_alloc mi p None Hi with "I") as "[I #M]".
    iMod (ghost_mem_auth_alloc mv p Vundef Hv with "A") as "[A V]".
    iDestruct (alloc_type_ptr Hagree (MkAllocId n) al ty sz
      (heap_type_class_free ty Hheap) Haid Hsz Hal Hnz with "Bo")
      as "#T".
    iModIntro. iExists p. iSplit.
    { iPureIntro. by rewrite Hm lookup_fmap Hv. }
    iSplitR "V".
    - iExists _, _. iFrame. iPureIntro. split.
      + by rewrite /= fmap_insert Hm.
      + by apply map_Forall_insert_2.
    - iApply _at_tptstoR_ghost_intro; first exact Hheap.
      iFrame "T M V". by iRight.
  Qed.
  (** ** Arrays *)

  (** A fresh allocation id for the authorities. *)
  Lemma fresh_aid (mv : smem_cells) (mi : smem_inj) (mb : smem_blocks) :
    exists n, MkAllocId n <> null_alloc_id /\
      (forall k, key_aid_num k = n -> mv !! k = None /\ mi !! k = None) /\
      (forall p, aid_num (ptr_alloc_id p) = n -> mb !! p = None).
  Proof.
    set used : gset N := {[0%N]} ∪ set_map key_aid_num (dom mv) ∪
      set_map key_aid_num (dom mi) ∪
      set_map (λ p, aid_num (ptr_alloc_id p)) (dom mb).
    exists (fresh used).
    have Hn : fresh used ∉ used by apply is_fresh.
    split_and!.
    - intros E. apply Hn. apply (f_equal alloc_id_car) in E.
      have -> : fresh used = 0%N by exact E. set_solver.
    - intros k Hk. split; apply not_elem_of_dom; intros Hin; apply Hn.
      + apply elem_of_union_l, elem_of_union_l, elem_of_union_r, elem_of_map.
        by exists k.
      + apply elem_of_union_l, elem_of_union_r, elem_of_map. by exists k.
    - intros p Hp. apply not_elem_of_dom. intros Hin. apply Hn.
      apply elem_of_union_r, elem_of_map. by exists p.
  Qed.

  Lemma storage_key_alloc_sub aid al ty esz (i : Z) :
    size_of σ ty = Some esz ->
    storage_key (alloc_ptr aid al ,, o_sub σ ty (i)) = inl (alloc_ptr_ aid al, (Z.of_N esz * i)%Z).
  Proof.
    intros Hsz.
    have E : alloc_ptr aid al ,, o_sub σ ty (i) =
      offset_ptr (alloc_ptr_ aid al) (o_id ,, o_sub σ ty i).
    { by rewrite _dot.unlock /DOT_dot. }
    rewrite E. apply (storage_key_offset σ).
    rewrite (eval_offset_dot σ o_id (o_sub σ ty i) 0 (Z.of_N esz * i)%Z);
      [by rewrite Z.add_0_l|done|exact (eval_o_sub' σ ty i esz Hsz)].
  Qed.

  (** The allocation of the cells of the indices [L], one by one. *)
  Lemma alloc_cells (pi : N -> ptr) (L : list N) mv mi :
    (forall i j, storage_key (pi i) = storage_key (pi j) -> i = j) ->
    NoDup L ->
    (forall i, i ∈ L -> mv !! storage_key (pi i) = None /\ mi !! storage_key (pi i) = None) ->
    map_Forall (λ _ oa, oa = None) mi ->
    ghost_mem_auth mv ∗ mem_inj_auth mi ⊢
    |==> ∃ mv' mi', ghost_mem_auth mv' ∗ mem_inj_auth mi' ∗
      ⌜snd <$> mv' = foldr (λ i m, <[storage_key (pi i) := Vundef]> m) (snd <$> mv) L⌝ ∗
      ⌜map_Forall (λ _ oa, oa = None) mi'⌝ ∗
      ⌜forall k, (forall i, i ∈ L -> k <> storage_key (pi i)) ->
         mv' !! k = mv !! k /\ mi' !! k = mi !! k⌝ ∗
      [∗ list] i ∈ L, val_ (pi i) Vundef 1$m ∗ mem_inj_own (pi i) None.
  Proof.
    intros Hinj. induction L as [|i L IH]; intros Hnd Hfr Hnone.
    - iIntros "[A I]". iModIntro. iExists mv, mi. iFrame.
      iSplit; first done. iSplit; first done. iSplit; last done.
      iPureIntro. by intros k _.
    - apply NoDup_cons in Hnd as [Hi Hnd].
      iIntros "AI".
      iMod (IH Hnd with "AI") as (mv' mi') "(A & I & %Hm' & %Hn' & %Hk' & L)".
      { intros j Hj. apply Hfr. by right. }
      { exact Hnone. }
      have Hnot : forall j, j ∈ L -> storage_key (pi i) <> storage_key (pi j).
      { intros j Hj E. apply Hinj in E. subst. contradiction. }
      destruct (Hk' (storage_key (pi i)) Hnot) as [Ev Ei].
      destruct (Hfr i ltac:(by left)) as [Fv Fi].
      iMod (ghost_mem_auth_alloc mv' (pi i) Vundef with "A") as "[A V]".
      { by rewrite Ev. }
      iMod (mem_inj_auth_alloc mi' (pi i) None with "I") as "[I M]".
      { by rewrite Ei. }
      iModIntro. iExists _, _. iFrame. iPureIntro. split_and!.
      + by rewrite fmap_insert Hm'.
      + by apply map_Forall_insert_2.
      + intros k Hk. rewrite !lookup_insert_ne.
        * apply Hk'. intros j Hj. apply Hk. by right.
        * intros <-. apply (Hk i); [constructor|done].
        * intros <-. apply (Hk i); [constructor|done].
  Qed.

  (** The laws [mem_interp_alloc_array] and [mem_interp_claim_array] in one
      law: the machine allocates the array and gives the elements to the
      program in one step. The memory does not keep arrays. The elements
      have a positive size: each element then has its own storage
      location. The premise [strides_agree] is necessary for [type_ptr]
      (see there). *)
  Lemma sstate_interp_alloc_array (Hagree : strides_agree) s ty n esz asz :
    is_heap_type ty -> size_of σ ty = Some esz -> esz <> 0%N ->
    size_of σ (Tarray ty n) = Some asz ->
    sstate_interp s ⊢
    |==> ∃ p s', sstate_interp s' ∗
      ⌜s_cells s' = foldr (λ i m, <[storage_key (p ,, o_sub σ ty (Z.of_N i)) := Vundef]> m)
                      (s_cells s) (seqN 0 n)⌝ ∗
      type_ptr (Tarray ty n) p ∗
      [∗ list] i ∈ seqN 0 n, (p ,, o_sub σ ty (Z.of_N i)) |-> tptstoR ty 1$m Vundef.
  Proof.
    intros Hheap Hsz Hesz Hasz.
    iDestruct 1 as (mv mi) "(A & I & B & C & %Hm & %Hnone)".
    destruct (align_of_size_of_some ty esz Hsz) as (al & Hal & Hnz).
    have Hal' : align_of (Tarray ty n) = Some al by rewrite align_of_array.
    destruct (fresh_aid mv mi (s_blocks s)) as (an & Haid & Hfk & Hfb).
    set p := alloc_ptr (MkAllocId an) al.
    set akey := λ i : N, inl (alloc_ptr_ (MkAllocId an) al, (Z.of_N esz * Z.of_N i)%Z)
      : storage_location.
    have Hpi : forall i, storage_key (p ,, o_sub σ ty (Z.of_N i)) = akey i.
    { intros i. by apply storage_key_alloc_sub. }
    have Hinj : forall i j, storage_key (p ,, o_sub σ ty (Z.of_N i)) =
      storage_key (p ,, o_sub σ ty (Z.of_N j)) -> i = j.
    { intros i j. rewrite !Hpi. intros E. injection E as E. nia. }
    iMod (blocks_auth_alloc _ p 0 (Z.of_N asz + 1) with "B") as "[B #Bo]".
    { by apply Hfb. }
    iDestruct (alloc_type_ptr Hagree (MkAllocId an) al (Tarray ty n) asz
      (heap_type_class_free ty Hheap) Haid Hasz Hal' Hnz
      with "Bo") as "#T".
    iMod (alloc_cells (λ i, p ,, o_sub σ ty (Z.of_N i)) (seqN 0 n) mv mi Hinj
      (NoDup_seqN 0 n) with "[$A $I]") as (mv' mi') "(A & I & %Hm' & %Hn' & _ & L)".
    { intros i _. rewrite Hpi. by apply Hfk. }
    { exact Hnone. }
    iModIntro.
    iExists p, (SState (snd <$> mv') (<[p := (0%Z, (Z.of_N asz + 1)%Z)]> (s_blocks s))
      (s_code s)).
    iSplitR "L".
    { iExists mv', mi'. iFrame. by iPureIntro. }
    iSplit; first (iPureIntro; by rewrite /= Hm' -Hm).
    iSplit; first done.
    iApply (big_sepL_impl with "L"). iIntros "!>" (k i Hk) "[V M]".
    have Hi : (i < n)%N.
    { apply list_elem_of_lookup_2 in Hk. apply elem_of_seqN in Hk. lia. }
    iApply _at_tptstoR_ghost_intro; first exact Hheap.
    iFrame "V M". iSplit; last by iRight.
    iApply (VALID_PTR.type_ptr_o_sub p i n ty Hi with "T").
  Qed.
End with_cpp.
