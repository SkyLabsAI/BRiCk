(*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)

(** * A machine memory over the simple model

This file gives a witness for the scalar memory laws of
[model/opsem/state_interp.v] (class [StateInterp]: [mem_interp_load],
[mem_interp_store], [mem_interp_alloc], and a free law) in the consistency
model [SimpleCPP] of [model/simple_pred.v].

What this file shows:

- [smem_interp m] ("the machine memory is [m]") owns the authoritative
  parts of three ghost maps of the model: the C++ values
  ([ghost_mem_auth]), the map from storage locations to addresses
  ([mem_inj_auth]) and the block ranges ([blocks_auth]). Its invariant:
  each location in the [mem_inj] authority maps to [None]. Thus each cell
  of this memory is a ghost cell, and a physical cell
  ([mem_inj_own p (Some a)]) contradicts [smem_interp m].
- The laws: load ([smem_interp_load]), store with a change of constness
  ([smem_interp_store]), the step relation of a store
  ([smem_interp_store_step]), free ([smem_interp_free]) and allocation
  ([smem_interp_alloc]). The allocation law gives a fresh allocation id and
  the [type_ptr] of the new object.

What this file does not show:

- It is not an instance of [StateInterp]. The development in [model/opsem]
  is built over the axiomatized modules ([PTRS_INTF_AXIOM],
  [Declare Module L]), not over [SimpleCPP].
- It does not use the physical bytes ([heap_own], [vbyte]). [vbyte] is a
  [Parameter] of [SimpleCPP_VIRTUAL] with no update lemma, thus a store to a
  physical cell is not possible in this model.
- The model axioms [tptsto_live] and [tptsto_same_address_frac] are not
  examined. The allocation law does not give [live_ptr p]: [live_alloc_id]
  is a [Parameter] of the model.

Why the model changed: before this file, the ghost maps had no
authoritative part, and [tptsto_ghost_update] changed the value of a ghost
cell without the machine memory. With that lemma, no predicate on a memory
can satisfy a load law and hold together with a full ghost cell that has a
defined value. Now [val_update] and [tptsto_ghost_update] take and give
back the authority [ghost_mem_auth]. *)

Require Import iris.bi.monpred.
Require Import iris.base_logic.lib.iprop.
Require Import iris.base_logic.lib.own.
Require Import skylabs.iris.extra.base_logic.iprop_own.
Require Import skylabs.iris.extra.base_logic.own_instances.
Require Import iris.algebra.auth.
Require Import iris.algebra.gmap.
Require Import skylabs.prelude.base.
Require Import skylabs.lang.cpp.syntax.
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

(** A concrete machine memory: the C++ value of each storage location. *)
Definition smem : Type := gmap storage_location val.

(** A load of [p] gives the value [v]. *)
Definition smem_load (m : smem) (p : ptr) (v : val) : Prop :=
  m !! storage_key p = Some v.

(** A store of [v] to [p] gives the memory [m']. *)
Definition smem_store (m : smem) (p : ptr) (v : val) (m' : smem) : Prop :=
  is_Some (m !! storage_key p) /\ m' = <[storage_key p := v]> m.

(** The number of the allocation id of a key; [0] if there is none. *)
Definition aid_num (oaid : option alloc_id) : N :=
  match oaid with Some aid => alloc_id_car aid | None => 0%N end.
Definition key_aid_num (k : storage_location) : N :=
  match k with
  | inl (root, _) => aid_num (root_ptr_alloc_id root)
  | inr p => aid_num (ptr_alloc_id p)
  end.

(** The contents of the three authorities. *)
Definition smem_cells : Type := gmap storage_location (cQp.t * val).
Definition smem_inj : Type := gmap storage_location (option N).
Definition smem_blocks : Type := gmap ptr (Z * Z).

Section with_cpp.
  Context {thread_info : biIndex} {Σ : gFunctors}
    {Hlogic : SimpleCPP.cpp_logic thread_info Σ}.
  #[local] Existing Instance Hlogic.
  Context {σ : genv}.

  (** The state interpretation. *)
  Definition smem_interp (m : smem) : mpred :=
    ∃ (mv : smem_cells) (mi : smem_inj) (mb : smem_blocks),
      ghost_mem_auth mv ∗ mem_inj_auth mi ∗ blocks_auth mb ∗
      ⌜m = snd <$> mv⌝ ∗ ⌜map_Forall (λ _ oa, oa = None) mi⌝.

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

  (** In [smem_interp], each cell is a ghost cell. *)
  Lemma smem_interp_ghost_cell m p oa :
    smem_interp m ∗ mem_inj_own p oa ⊢ ⌜oa = None⌝.
  Proof.
    iIntros "[I M]". iDestruct "I" as (mv mi mb) "(_ & I & _ & _ & %Hnone)".
    iDestruct (mem_inj_auth_lookup with "[$I $M]") as %Hoa.
    iPureIntro. exact (Hnone _ _ Hoa).
  Qed.

  (** ** Load *)

  Lemma smem_interp_load m ty q p v :
    smem_interp m ⊢ tptsto ty q p v -∗ ⌜smem_load m p v⌝.
  Proof.
    iDestruct 1 as (mv mi mb) "(A & I & _ & %Hm & %Hnone)". iIntros "T".
    iDestruct (tptsto_view with "T") as (oa) "[M E]".
    iDestruct (mem_inj_auth_lookup with "[$I $M]") as %Hoa.
    rewrite (Hnone _ _ Hoa).
    iDestruct (ghost_mem_auth_lookup with "[$A $E]") as %[q' Hq'].
    iPureIntro. by rewrite /smem_load Hm lookup_fmap Hq'.
  Qed.

  (** ** Store *)

  (** A store needs the full mutable cell and gives a cell with the
      constness [c]. *)
  Lemma smem_interp_store m ty p v0 v c :
    smem_interp m ⊢ tptsto ty 1$m p v0 -∗ has_type_or_undef v ty -∗
    |==> smem_interp (<[storage_key p := v]> m) ∗ tptsto ty (cQp.mk c 1) p v.
  Proof.
    iDestruct 1 as (mv mi mb) "(A & I & B & %Hm & %Hnone)". iIntros "T Hv".
    iAssert (mem_inj_own p None) as "#M".
    { iDestruct (tptsto_view with "T") as (oa) "[#M _]".
      iDestruct (mem_inj_auth_lookup with "[$I $M]") as %Hoa.
      by rewrite (Hnone _ _ Hoa). }
    iMod (tptsto_ghost_update ty p v0 v c mv with "[$A $T $Hv $M]") as "[A $]".
    iModIntro. iExists _, mi, mb. iFrame. iPureIntro. split; last done.
    by rewrite fmap_insert Hm.
  Qed.

  (** The machine store step exists for each cell that the program owns. *)
  Lemma smem_interp_store_step m ty q p v0 v :
    smem_interp m ⊢ tptsto ty q p v0 -∗
    ⌜smem_store m p v (<[storage_key p := v]> m)⌝.
  Proof.
    iIntros "I T". iDestruct (smem_interp_load with "I T") as %Hl.
    iPureIntro. split; last done. by exists v0.
  Qed.

  (** ** Free *)

  Lemma ghost_mem_auth_delete mv p v :
    ghost_mem_auth mv ∗ val_ p v 1$m ⊢
    |==> ghost_mem_auth (delete (storage_key p) mv).
  Proof.
    rewrite /val_ /ghost_mem_own /ghost_mem_auth -own_op.
    apply own_update. rewrite fmap_delete.
    apply auth_update_dealloc, delete_singleton_local_update. apply _.
  Qed.

  (** Free removes the cell from the memory. The [mem_inj] and the block
      entries stay: their fragments are persistent. *)
  Lemma smem_interp_free m ty p v :
    smem_interp m ⊢ tptsto ty 1$m p v -∗
    |==> smem_interp (delete (storage_key p) m).
  Proof.
    iDestruct 1 as (mv mi mb) "(A & I & B & %Hm & %Hnone)". iIntros "T".
    iDestruct (tptsto_view with "T") as (oa) "[M E]".
    iDestruct (mem_inj_auth_lookup with "[$I $M]") as %Hoa.
    rewrite (Hnone _ _ Hoa).
    iMod (ghost_mem_auth_delete with "[$A $E]") as "A".
    iModIntro. iExists _, mi, mb. iFrame. iPureIntro. split; last done.
    by rewrite fmap_delete Hm.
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

  (** A block [[0, sz + 1)] at an address [al] that is aligned for [ty]
      gives [type_ptr ty] for its start. The block has one more byte than
      [ty], thus also an object of size [0] has a strictly valid start. *)
  Lemma alloc_type_ptr aid al ty sz :
    aid <> null_alloc_id -> size_of σ ty = Some sz ->
    align_of ty = Some al -> al <> 0%N ->
    blocks_own (alloc_ptr aid al) 0 (Z.of_N sz + 1) ⊢ type_ptr ty (alloc_ptr aid al).
  Proof.
    intros Haid Hsz Hal Hnz. iIntros "#B". rewrite /type_ptr.
    iSplit.
    { iPureIntro. intros E. apply (f_equal ptr_alloc_id) in E.
      simpl in E. injection E as E. contradiction. }
    iSplit.
    { iPureIntro. exists al. split; first done. left. exists al.
      split; [done|apply N.divide_refl]. }
    iSplit; first (iPureIntro; by exists sz).
    rewrite /_valid_ptr _dot.unlock /DOT_dot /=.
    have Hroot : raw_path_valid pred.Strict (alloc_ptr_ aid al) 0 (Z.of_N sz + 1) [].
    { apply (raw_path_valid_nil _ _ _ _ al); try done. left; lia. }
    iSplit.
    - iRight. iExists 0%Z, (Z.of_N sz + 1)%Z. iFrame "B".
      iSplit; first (iPureIntro; exists aid; split; done).
      iPureIntro. exact Hroot.
    - iRight. iExists 0%Z, (Z.of_N sz + 1)%Z. iFrame "B".
      iSplit; first (iPureIntro; exists aid; split; done).
      iPureIntro.
      rewrite /simple_pointers_utils.o_sub_off size_of_sub_type Hsz /=.
      apply (raw_path_valid_snoc _ _ _ _ [] _ (Z.of_N sz) (al + sz)%N Hroot).
      + rewrite /eval_raw_offset /=. cbn. f_equal. lia.
      + rewrite /= address_sums.offset_vaddr_eq /=; last lia.
        by rewrite Z.mul_1_l -N2Z.inj_add N2Z.id.
      + lia.
      + left; lia.
  Qed.

  (** Allocation of an uninitialized object of a heap type [ty] with a
      size. The new object has a fresh allocation id, a fresh location in
      each authority, and an address that is aligned for [ty]. *)
  Lemma smem_interp_alloc m ty sz :
    is_heap_type ty -> size_of σ ty = Some sz ->
    smem_interp m ⊢
    |==> ∃ p, ⌜m !! storage_key p = None⌝ ∗
      smem_interp (<[storage_key p := Vundef]> m) ∗ tptsto ty 1$m p Vundef.
  Proof.
    intros Hheap Hsz. iDestruct 1 as (mv mi mb) "(A & I & B & %Hm & %Hnone)".
    destruct (align_of_size_of_some ty sz Hsz) as (al & Hal & Hnz).
    set used : gset N := {[0%N]} ∪ set_map key_aid_num (dom mv) ∪
      set_map key_aid_num (dom mi) ∪
      set_map (λ p, aid_num (ptr_alloc_id p)) (dom mb).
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
    have Hb : mb !! p = None.
    { apply not_elem_of_dom. intros Hin. apply Hn.
      apply elem_of_union_r, elem_of_map. by exists p. }
    iMod (blocks_auth_alloc mb p 0 (Z.of_N sz + 1) Hb with "B") as "[B #Bo]".
    iMod (mem_inj_auth_alloc mi p None Hi with "I") as "[I #M]".
    iMod (ghost_mem_auth_alloc mv p Vundef Hv with "A") as "[A V]".
    iDestruct (alloc_type_ptr (MkAllocId n) al ty sz Haid Hsz Hal Hnz with "Bo")
      as "#T".
    iModIntro. iExists p. iSplit.
    { iPureIntro. by rewrite Hm lookup_fmap Hv. }
    iSplitR "V".
    - iExists _, _, _. iFrame. iPureIntro. split.
      + by rewrite fmap_insert Hm.
      + by apply map_Forall_insert_2.
    - iApply tptsto_ghost_intro; first exact Hheap.
      iFrame "T M V". by iRight.
  Qed.
End with_cpp.
