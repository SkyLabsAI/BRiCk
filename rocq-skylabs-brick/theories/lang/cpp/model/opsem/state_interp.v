(*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)

(** * The state interpretation of the abstract machine

[StateInterp] connects the memory of the machine ([MachineMem]) to the
predicates of the logic ([CPP_LOGIC]). It is the interface between the model
of the weakest preconditions (this directory) and a model of the points-to
predicates (for example, [model/simple_pred.v]).

Each law is a law of the Iris state interpretation: it uses the
authoritative part [mem_interp m] and a fragment that the logic owns. *)

Require Import iris.program_logic.weakestpre.
Require Import skylabs.iris.extra.proofmode.proofmode.

Require Import skylabs.lang.cpp.logic.
Require Import skylabs.lang.cpp.model.opsem.machine.

Class StateInterp `{!cpp_logic thread_info Σ} (σ : genv) {MM : MachineMem} : Type :=
{ mem_interp : mem -> iProp Σ

  (** A load gives a value that represents the value of the points-to
      predicate. *)
; mem_interp_load : forall m ty q p v,
    ⎡mem_interp m⎤ -∗ tptsto ty q p v -∗
    [| (exists w, mem_load σ m ty p w) /\
       (forall w, mem_load σ m ty p w -> val_related ty v w) |]

  (** A store needs the full mutable ownership of the object. The new
      points-to predicate has a well-typed value that the machine value
      represents. The typing premise is necessary: a points-to predicate
      with an ill-typed value is contradictory in BRiCk. *)
; mem_interp_store : forall m ty c p v0 w v,
    val_related ty v w ->
    ⎡mem_interp m⎤ -∗ tptsto ty (cQp.mut 1) p v0 -∗ has_type v ty -∗
    [| exists m', mem_store σ m ty c p w m' |] ∗
    (∀ m', [| mem_store σ m ty c p w m' |] ==∗
       ⎡mem_interp m'⎤ ∗ tptsto ty (cQp.mk c 1) p v)

  (** An allocation gives an uninitialized object. *)
; mem_interp_alloc : forall m ty p m',
    mem_alloc σ m ty p m' ->
    ⎡mem_interp m⎤ ==∗ ⎡mem_interp m'⎤ ∗ tptsto ty (cQp.mut 1) p Vundef

  (** The allocation of an array of [n] scalars ([Aalloc_array]). The
      machine keeps the uninitialized elements; the program gets them with
      [mem_interp_claim_array] when the initialization starts.

      Why a memory model can satisfy this law and the next one: the memory
      has a set of "kept arrays" [(ty, n, p)]. [mem_interp m] owns, for each
      kept array, the points-to predicates of its elements (the same
      predicates as for [mem_interp_alloc]) and the persistent
      [type_ptr (Tarray ty n) p]. [mem_alloc_array] holds only for a fresh
      block that is aligned for [ty] and has the size [n * size_of ty]
      (thus, only if [size_of ty] and [align_of ty] exist, [ty] is a heap
      type and [0 < n]: the machine allocates only such arrays); the new
      block becomes a kept array. *)
; mem_interp_alloc_array : forall m ty n p m',
    mem_alloc_array σ m ty n p m' ->
    ⎡mem_interp m⎤ ==∗ ⎡mem_interp m'⎤

  (** The machine gives a kept array to the program ([Aclaim_array]):
      [mem_claim_array] holds only if [(ty, n, p)] is a kept array, and [m']
      no longer keeps it. Thus each kept array is given once. This law agrees
      with the axioms of BRiCk:
      - [type_ptr_o_sub] gives [type_ptr ty] for each element, as
        [tptsto_type_ptr] does; [type_ptr_aligned_pure] and
        [type_ptr_strict_valid] hold for an aligned live block;
      - the elements hold [Vundef] ([tptsto_welltyped] permits it) with the
        mutable full fraction; a <<const>> element becomes constant with its
        initializing store ([mem_store] with [c = true]);
      - the zero-length array does not occur: the model keeps only arrays
        with [0 < n].
      The machine frees the elements one by one ([mem_interp_free]); the model
      frees the block when its last element is freed. *)
; mem_interp_claim_array : forall m ty n p m',
    mem_claim_array σ m ty n p m' ->
    ⎡mem_interp m⎤ ==∗ ⎡mem_interp m'⎤ ∗ type_ptr (Tarray ty n) p ∗
      [∗ list] i ∈ seqN 0 n, tptsto ty (cQp.mut 1) (p .[ ty ! Z.of_N i ]) Vundef

  (** A deallocation needs the full ownership of the object. *)
; mem_interp_free : forall m ty c p v,
    ⎡mem_interp m⎤ -∗ tptsto ty (cQp.mk c 1) p v -∗
    [| exists m', mem_free σ m ty p m' |] ∗
    (∀ m', [| mem_free σ m ty p m' |] ==∗ ⎡mem_interp m'⎤)

  (** The change of the constness of an object needs the full ownership of
      the object. *)
; mem_interp_retag : forall m ty c c' p v,
    ⎡mem_interp m⎤ -∗ tptsto ty (cQp.mk c 1) p v -∗
    [| exists m', mem_retag σ m ty c c' p m' |] ∗
    (∀ m', [| mem_retag σ m ty c c' p m' |] ==∗
       ⎡mem_interp m'⎤ ∗ tptsto ty (cQp.mk c' 1) p v)

  (** The operators that depend on the memory. *)
; mem_interp_binop : forall m tu tu' o t1 t2 t v1 v2 v',
    sub_module tu tu' ->
    ⎡mem_interp m⎤ -∗ eval_binop_impure tu o t1 t2 t v1 v2 v' -∗
    [| mem_binop σ m tu' o t1 t2 t v1 v2 v' |]

  (** Each valid pointer has an address. The pointer comparison axioms of
      BRiCk ([eval_ptr_eq], [eval_ptr_lt], ...) give each result for a
      pointer without an address: [ptr_comparable] is vacuous there. Thus
      [mem_interp_binop] and the determinism of the operators
      ([m_binop_det]) are contradictory if such a pointer is valid. This law
      makes the requirement explicit. No proof uses it. The model
      [model/simple_pred.v] gives each valid pointer an address. *)
; mem_interp_valid_vaddr : forall m p,
    ⎡mem_interp m⎤ -∗ valid_ptr p -∗ [| is_Some (ptr_vaddr p) |]

  (** A valid reference in the logic is a valid reference in the memory.
      [reference_to] is persistent, thus [mem_ref] cannot depend on the
      lifetime of the object: it does not detect a use after the end of the
      lifetime. *)
; mem_interp_ref : forall m ty p,
    ⎡mem_interp m⎤ -∗ reference_to ty p -∗ [| mem_ref σ m ty p |]

  (** The dynamic type of an object, for a virtual call ([resolve_virtual]).
      A derivation in the logic with a path that is not empty is the only
      derivation of [p] for the class [cls] in the memory. Any fraction is
      sufficient: the dispatch only reads the derivation.

      Why a memory model can satisfy this law together with the axioms of
      [mdc_path] ([logic/pred.v]):
      - The memory has a partial map [vt] from pointers to pairs
        [(cls, path)], with [path <> nil]: the "vtable pointer" of each
        object with a settled identity. [mem_derivation σ m p cls path] is
        [vt m !! p = Some (cls, path)]. Thus the relation is deterministic,
        and the right side of the law holds when [vt m !! p] is that pair.
      - [mem_interp m] owns the authoritative part [● vt m] of a view camera.
        The fragment at [p] is a fraction (with the constness, [cQp.t]) and
        an agreement on a pair [(cls, path)]. The view relation is: for each
        fragment [(q, (cls, path))] at [p] with [path <> nil],
        [vt m !! p = Some (cls, path)]; a fragment with the path [nil]
        (an unsettled identity) has no constraint. The relation is closed
        under smaller fragments (smaller fraction, same pair).
        [mdc_path cls path q p] is the fragment [(q, (cls, path))] at [p]
        with the persistent [strict_valid_ptr p].
      - [mdc_path_cfractional], [mdc_path_cfrac_valid]: the fraction of the
        fragment. [mdc_path_agree]: the agreement on the pair (two different
        derivations for one pointer are not valid). [mdc_path_timeless]: the
        camera is discrete. [mdc_path_strict_valid]: the persistent part.
      - [mdc_path_forget] changes the full fragment [(1, (cls, path))] to
        [(1, (cls, nil))] without a step and without [mem_interp]: that is a
        frame-preserving update, because a full fragment excludes other
        fragments at [p], and the view relation does not constrain the path
        [nil]. The memory keeps its entry; the law does not apply to [nil].
      - Objects under construction or destruction: the tokens of the bases
        are unsettled ([unsettledR], path [nil]) while the identity changes,
        and the law does not constrain them. A change from [nil] to a path
        that is not empty ([wp_init_identity], [wp_settle_identity]) needs
        the full fragments and must be a step of the machine that sets
        [vt m !! p] (the model updates [●] and [◯] together). The change from
        a path to [nil] ([wp_unsettle_identity], [wp_revert_identity]) can
        be a ghost update, as [mdc_path_forget]. A change of the constness
        ([wp_const]) keeps the pair.
      - A memory can remove the entry of [p] at the end of the lifetime of
        the object (then a virtual call through a dangling pointer has no
        step); the logic then has no fragment with a path at [p]. *)
; mem_interp_derivation : forall m (p : ptr) cls path q,
    path <> nil ->
    ⎡mem_interp m⎤ -∗ p |-> derivationR cls path q -∗
    [| forall path', mem_derivation σ m p cls path' <-> path' = path |]

  (** The code of the program. The memory has one code [o] at each pointer
      ([mem_code_det]). The code assertions of BRiCk are closed under
      [ObjValue_ler] ([code_at_mono]), and [ObjValue_ler] does not compare
      all fields (for example, [f_exception]). Thus a code assertion for [f]
      gives only that [f] is less than or equal to the code in the memory. *)
; mem_interp_code_at : forall m f p,
    f.(f_body) <> None ->
    ⎡mem_interp m⎤ -∗ code_at f p -∗
    [| exists o, mem_code σ p o /\ ObjValue_ler (Ofunction f) o |]
; mem_interp_method_at : forall m f p,
    f.(m_body) <> None ->
    ⎡mem_interp m⎤ -∗ method_at f p -∗
    [| exists o, mem_code σ p o /\ ObjValue_ler (Omethod f) o |]
; mem_interp_ctor_at : forall m f p,
    f.(c_body) <> None ->
    ⎡mem_interp m⎤ -∗ ctor_at f p -∗
    [| exists o, mem_code σ p o /\ ObjValue_ler (Oconstructor f) o |]
; mem_interp_dtor_at : forall m f p,
    f.(d_body) <> None ->
    ⎡mem_interp m⎤ -∗ dtor_at f p -∗
    [| exists o, mem_code σ p o /\ ObjValue_ler (Odestructor f) o |]

  (** The program is loaded: the symbols of the translation unit of the
      program ([genv_tu σ]) are in the memory. *)
; mem_interp_module : forall m,
    ⎡mem_interp m⎤ -∗ denoteModule (genv_tu σ)

  (** The storage of a local object of class type ([Aalloc_obj]). The
      machine keeps the storage; the program gets it with
      [mem_interp_claim_obj] when the constructor call starts. Why a memory
      model can satisfy this law and the next ones (see also the comment of
      [mem_interp_alloc_array]): [tblockR (Tnamed cls) q] is abstract, with
      the axioms timeless, fractional, [CFracValid0] and [nonnullR] for a
      positive size, and [validR] ([logic/heap_pred/block.v]). The model
      takes for it the full-size definition that block.v mentions: the
      [size_of] bytes ([blockR]) with the alignment of [cls], for a class
      with a sound layout (field offsets in the bounds and aligned), and
      [False] for other classes. The memory has a set of "kept blocks"
      [(ty, p)]; [mem_interp m] owns [p |-> tblockR ty 1] for each of them.
      [mem_alloc_obj] holds only for a fresh, aligned block of a class with
      a sound layout and a positive size; the block becomes a kept block. *)
; mem_interp_alloc_obj : forall m ty p m',
    mem_alloc_obj σ m ty p m' ->
    ⎡mem_interp m⎤ ==∗ ⎡mem_interp m'⎤

  (** The machine gives a kept block to the program ([Aclaim_obj]):
      [mem_claim_obj] holds only if [(ty, p)] is a kept block, and [m'] no
      longer keeps it. [type_ptr ty p] holds for the aligned block of an
      allocated object of type [ty] ([type_ptr_aligned_pure],
      [type_ptr_strict_valid]; [type_ptr_o_field_type_ptr] holds because the
      model also makes [type_ptr] of the fields true for the block of a
      class with a sound layout). [type_ptr] does not state that an object
      is alive, thus it can hold before the construction. *)
; mem_interp_claim_obj : forall m ty p m',
    mem_claim_obj σ m ty p m' ->
    ⎡mem_interp m⎤ ==∗ ⎡mem_interp m'⎤ ∗ type_ptr ty p ∗ _at p (tblockR ty (cQp.mut 1))

  (** A deallocation of the storage of a class object needs the full
      ownership of the storage. The model frees the block when [p] is the
      start of an allocated block; else it keeps the bytes and makes them
      inaccessible (as [mem_interp_free] does for a member). *)
; mem_interp_free_obj : forall m ty p,
    ⎡mem_interp m⎤ -∗ _at p (tblockR ty (cQp.mut 1)) -∗
    [| exists m', mem_free_obj σ m ty p m' |] ∗
    (∀ m', [| mem_free_obj σ m ty p m' |] ==∗ ⎡mem_interp m'⎤)

  (** The start of the construction of an object of a class of
      [struct_scalars] ([Aopen_struct], [wp_ctor]): the storage becomes the
      uninitialized fields (as [mem_interp_alloc]) and the padding
      ([struct_padding], which [structR] is). Why a model can satisfy it:
      the model splits the bytes of the block by the layout of [cls]; the
      bytes that no field covers and a ghost token for [(p, cls)] are the
      padding. The axioms of [struct_padding] hold: it is fractional and
      timeless; [CFracValid0] holds because [tblockR (Tnamed cls) 1] is
      exclusive for a class of positive size ([tblockR_observe_frac_valid];
      [struct_scalars] requires [0 < s_size]), thus the model gives at most
      one token for [(p, cls)]; [type_ptr (Tnamed cls) p] holds as for
      [mem_interp_claim_obj]; the block is live ([struct_padding_live]). *)
; mem_interp_open_struct : forall m cls st flds p,
    (genv_tu σ).(types) !! cls = Some (Gstruct st) -> struct_scalars st = Some flds ->
    ⎡mem_interp m⎤ -∗ _at p (tblockR (Tnamed cls) (cQp.mut 1)) -∗
    [| exists m', mem_open_struct σ m cls p m' |] ∗
    (∀ m', [| mem_open_struct σ m cls p m' |] ==∗
       ⎡mem_interp m'⎤ ∗ struct_padding p cls (cQp.mut 1) ∗
       [∗ list] f ∈ flds, tptsto f.2 (cQp.mut 1) (p ,, o_field σ (Field cls f.1)) Vundef)

  (** The end of the object at the end of its destructor ([Aclose_struct],
      [wp_dtor]): the inverse of [mem_interp_open_struct]. The fields can
      hold any value, and can be <<const>>. The model joins the bytes of
      the fields and of the padding to the block again; the token of
      [(p, cls)] ends. *)
; mem_interp_close_struct : forall m cls st flds p,
    (genv_tu σ).(types) !! cls = Some (Gstruct st) -> struct_scalars st = Some flds ->
    ⎡mem_interp m⎤ -∗ struct_padding p cls (cQp.mut 1) -∗
    ([∗ list] f ∈ flds, ∃ c v, tptsto f.2 (cQp.mk c 1) (p ,, o_field σ (Field cls f.1)) v) -∗
    [| exists m', mem_close_struct σ m cls p m' |] ∗
    (∀ m', [| mem_close_struct σ m cls p m' |] ==∗
       ⎡mem_interp m'⎤ ∗ _at p (tblockR (Tnamed cls) (cQp.mut 1)))
}.
#[global] Arguments StateInterp {_ _ _} _ {_}.
#[global] Arguments mem_interp {_ _ _ _ _ _} _.

(** The Iris instance for the language of the machine. The invariants are
    the invariants of the logic ([cpp_has_inv]). Thus, the fancy update of
    [mpred] is the fancy update of the weakest precondition.

    This is not a typeclass instance: as an instance, it gives a second
    [invGS] ([iris_invGS]) to the instance resolution, and a fancy update in
    a new statement can then use it in place of [cpp_has_inv]. The two are
    convertible but not syntactically equal, and the proof mode needs the
    syntactic equality. *)
Definition opsem_irisGS `{!cpp_logic thread_info Σ} {σ : genv} {MM : MachineMem}
    {SI : StateInterp σ} : irisGS (cpp_lang σ) Σ :=
{| iris_invGS := cpp_has_inv
 ; state_interp m _ _ _ := mem_interp m
 ; fork_post _ := True%I
 ; num_laters_per_step _ := 0
 ; state_interp_mono _ _ _ _ := fupd_intro _ _ |}.
