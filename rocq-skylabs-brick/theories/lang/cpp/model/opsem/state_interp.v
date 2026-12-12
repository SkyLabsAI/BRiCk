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

(** The fragments of one field [f] of the object of class [cls] at [p]
    after [Aopen_struct] ([fld_opened]) and before [Aclose_struct]
    ([fld_closed]). A scalar field is an uninitialized object at the open,
    and an object with any value and any constness at the close. A class
    field is a block that the machine keeps at the open (the program claims
    it with [Aclaim_obj] when the constructor of the field starts), and the
    program gives its storage back ([tblockR]) at the close, as the
    destructor of the field returns it ([wp_destructor]). *)
Definition fld_opened `{!cpp_logic thread_info Σ} (σ : genv) (cls : globname) (p : ptr)
    (f : field_name.t * fld_kind) : mpred :=
  match f.2 with
  | FKscalar ty => (p ,, o_field σ (Field cls f.1)) |-> tptstoR ty (cQp.mut 1) Vundef
  | FKclass c => type_ptr (Tnamed c) (p ,, o_field σ (Field cls f.1))
  end.

Definition fld_closed `{!cpp_logic thread_info Σ} (σ : genv) (cls : globname) (p : ptr)
    (f : field_name.t * fld_kind) : mpred :=
  match f.2 with
  | FKscalar ty => ∃ c v, (p ,, o_field σ (Field cls f.1)) |-> tptstoR ty (cQp.mk c 1) v
  | FKclass c => _at (p ,, o_field σ (Field cls f.1)) (tblockR (Tnamed c) (cQp.mut 1))
  end.

(** The identity tokens of the object of class [cls] at [p] before
    ([ident_pre]) and after ([ident_post]) the identity change [op], in the
    translation unit [tu] ([wp_init_identity], [wp_revert_identity],
    [wp_settle_identity]). *)
Definition ident_pre `{!cpp_logic thread_info Σ} {σ : genv} (tu : translation_unit)
    (op : ident_op) (cls : globname) (p : ptr) : mpred :=
  match op with
  | IOinit => p |-> unsettledR tu false cls (cQp.mut 1)
  | IOrevert => p |-> derivationsR tu true cls [cls] (cQp.mut 1)
  | IOsettle => p |-> unsettledR tu true cls (cQp.mut 1)
  end.

Definition ident_post `{!cpp_logic thread_info Σ} {σ : genv} (tu : translation_unit)
    (op : ident_op) (cls : globname) (p : ptr) : mpred :=
  match op with
  | IOinit => p |-> derivationsR tu true cls [cls] (cQp.mut 1)
  | IOrevert => p |-> unsettledR tu false cls (cQp.mut 1)
  | IOsettle => p |-> derivationsR tu true cls [cls] (cQp.mut 1)
  end.

Class StateInterp `{!cpp_logic thread_info Σ} (σ : genv) {MM : MachineMem} : Type :=
{ mem_interp : mem -> iProp Σ

  (** A load gives a value that represents the value of the points-to
      predicate. *)
; mem_interp_load : forall m ty q (p : ptr) v,
    ⎡mem_interp m⎤ -∗ p |-> tptstoR ty q v -∗
    [| (exists w, mem_load σ m ty p w) /\
       (forall w, mem_load σ m ty p w -> val_related ty v w) |]

  (** A store needs the full mutable ownership of the object. The new
      points-to predicate has a well-typed value that the machine value
      represents. The typing premise is necessary: a points-to predicate
      with an ill-typed value is contradictory in BRiCk. *)
; mem_interp_store : forall m ty c (p : ptr) v0 w v,
    val_related ty v w ->
    ⎡mem_interp m⎤ -∗ p |-> tptstoR ty (cQp.mut 1) v0 -∗ has_type v ty -∗
    [| exists m', mem_store σ m ty c p w m' |] ∗
    (∀ m', [| mem_store σ m ty c p w m' |] ==∗
       ⎡mem_interp m'⎤ ∗ p |-> tptstoR ty (cQp.mk c 1) v)

  (** An allocation gives an uninitialized object. *)
; mem_interp_alloc : forall m ty (p : ptr) m',
    mem_alloc σ m ty p m' ->
    ⎡mem_interp m⎤ ==∗ ⎡mem_interp m'⎤ ∗ p |-> tptstoR ty (cQp.mut 1) Vundef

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
; mem_interp_alloc_array : forall m ty n (p : ptr) m',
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
; mem_interp_claim_array : forall m ty n (p : ptr) m',
    mem_claim_array σ m ty n p m' ->
    ⎡mem_interp m⎤ ==∗ ⎡mem_interp m'⎤ ∗ type_ptr (Tarray ty n) p ∗
      [∗ list] i ∈ seqN 0 n, (p .[ ty ! Z.of_N i ]) |-> tptstoR ty (cQp.mut 1) Vundef

  (** A deallocation needs the full ownership of the object. *)
; mem_interp_free : forall m ty c (p : ptr) v,
    ⎡mem_interp m⎤ -∗ p |-> tptstoR ty (cQp.mk c 1) v -∗
    [| exists m', mem_free σ m ty p m' |] ∗
    (∀ m', [| mem_free σ m ty p m' |] ==∗ ⎡mem_interp m'⎤)

  (** The change of the constness of an object needs the full ownership of
      the object. *)
; mem_interp_retag : forall m ty c c' (p : ptr) v,
    ⎡mem_interp m⎤ -∗ p |-> tptstoR ty (cQp.mk c 1) v -∗
    [| exists m', mem_retag σ m ty c c' p m' |] ∗
    (∀ m', [| mem_retag σ m ty c c' p m' |] ==∗
       ⎡mem_interp m'⎤ ∗ p |-> tptstoR ty (cQp.mk c' 1) v)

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
; mem_interp_valid_vaddr : forall m (p : ptr),
    ⎡mem_interp m⎤ -∗ valid_ptr p -∗ [| is_Some (ptr_vaddr p) |]

  (** A valid reference in the logic is a valid reference in the memory.
      [reference_to] is persistent, thus [mem_ref] cannot depend on the
      lifetime of the object: it does not detect a use after the end of the
      lifetime. *)
; mem_interp_ref : forall m ty (p : ptr),
    ⎡mem_interp m⎤ -∗ reference_to ty p -∗ [| mem_ref σ m ty p |]

  (** The dynamic type of an object, for a virtual call ([resolve_virtual]).
      A derivation in the logic with a path that is not empty is the only
      derivation of [p] for the class [cls] in the memory. Any fraction is
      sufficient: the dispatch only reads the derivation.

      Why a memory model can satisfy this law together with the axioms of
      [derivationR] ([logic/pred.v]):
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
        [p |-> derivationR cls path q] is the fragment [(q, (cls, path))] at [p]
        with the persistent [strict_valid_ptr p].
      - [derivationR_cfractional], [derivationR_cfrac_valid]: the fraction of the
        fragment. [derivationR_agree]: the agreement on the pair (two different
        derivations for one pointer are not valid). [derivationR_timeless]: the
        camera is discrete. [_at_derivationR_strict_valid]: the persistent part.
      - [derivationR_forget] changes the full fragment [(1, (cls, path))] to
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
        be a ghost update, as [derivationR_forget]. A change of the constness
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
; mem_interp_code_at : forall m f (p : ptr),
    f.(f_body) <> None ->
    ⎡mem_interp m⎤ -∗ p |-> func_atR f -∗
    [| exists o, mem_code σ p o /\ ObjValue_ler (Ofunction f) o |]
; mem_interp_method_at : forall m f (p : ptr),
    f.(m_body) <> None ->
    ⎡mem_interp m⎤ -∗ p |-> method_atR f -∗
    [| exists o, mem_code σ p o /\ ObjValue_ler (Omethod f) o |]
; mem_interp_ctor_at : forall m f (p : ptr),
    f.(c_body) <> None ->
    ⎡mem_interp m⎤ -∗ p |-> ctor_atR f -∗
    [| exists o, mem_code σ p o /\ ObjValue_ler (Oconstructor f) o |]
; mem_interp_dtor_at : forall m f (p : ptr),
    f.(d_body) <> None ->
    ⎡mem_interp m⎤ -∗ p |-> dtor_atR f -∗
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
      takes for it the bytes of the data size of [cls] ([blockR]) with the
      alignment of [cls] and a ghost token for [(p, cls)] (see
      [mem_interp_open_struct] for the reason: base subobjects), for a class
      with a sound layout (offsets of the fields and of the bases in the
      bounds and aligned; the classes of the fields and of the bases have a
      sound layout), and [False] for other classes. For a complete object,
      the allocation keeps the bytes after the data size. The token gives
      [CFracValid0] and [nonnullR] holds for the aligned live block. The
      memory has a set of "kept blocks"
      [(ty, p)]; [mem_interp m] owns [p |-> tblockR ty 1] for each of them.
      [mem_alloc_obj] holds only for a fresh, aligned block of a class with
      a sound layout and a positive size; the block becomes a kept block. *)
; mem_interp_alloc_obj : forall m ty (p : ptr) m',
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
; mem_interp_claim_obj : forall m ty (p : ptr) m',
    mem_claim_obj σ m ty p m' ->
    ⎡mem_interp m⎤ ==∗ ⎡mem_interp m'⎤ ∗ type_ptr ty p ∗ _at p (tblockR ty (cQp.mut 1))

  (** A kept block has the type of its object ([Acheck_obj]). Before a call
      that constructs its result in the storage at [p] ([wp_init_call]), the
      machine checks that it keeps the block [(ty, p)]: [mem_claim_obj]
      holds for some [m']. Why a model can satisfy it: [mem_interp m] owns
      [p |-> tblockR ty 1] of each kept block, and [type_ptr ty p] holds for
      it, as for [mem_interp_claim_obj]. [type_ptr] is persistent: the law
      moves no ownership, and [mem_interp m] stays. *)
; mem_interp_check_obj : forall m ty (p : ptr) m',
    mem_claim_obj σ m ty p m' ->
    ⎡mem_interp m⎤ -∗ ⎡mem_interp m⎤ ∗ type_ptr ty p

  (** The <<std::type_info>> objects ([Ftypeinfo], <<typeid>>). Why a
      model can satisfy this law:
      - The memory has a fixed table of objects with static storage
        duration: one object for each type [ty] of [typeid_ok], at distinct
        addresses, never modified and never freed ([expr.typeid]/1).
      - [mem_type_info σ m ty t p] holds only if [p] is the table entry of
        [ty] and [t] is, up to qualifiers, the class type of these objects.
        Then [type_ptr t p] holds forever, thus [reference_to t p]
        ([reference_to_intro]: the object is strictly valid and aligned).
      - [type_infoR] is a parameter of the logic with only the instances
        [Persistent] and [Affine]. The model interprets [p |-> type_infoR
        ty] as the persistent fact "[p] is the table entry of [ty]".
        One entry has one type; thus the spec of
        <<std::type_info::operator==>> ([specs/type_info.v]) agrees with
        the comparison of addresses.
      Both results are persistent: the law moves no ownership, and
      [mem_interp m] stays. *)
; mem_interp_type_info : forall m ty t (p : ptr),
    mem_type_info σ m ty t p ->
    ⎡mem_interp m⎤ -∗ ⎡mem_interp m⎤ ∗ p |-> type_infoR ty ∗ reference_to t p

  (** A deallocation of the storage of a class object needs the full
      ownership of the storage. The model frees the block when [p] is the
      start of an allocated block; else it keeps the bytes and makes them
      inaccessible (as [mem_interp_free] does for a member). *)
; mem_interp_free_obj : forall m ty (p : ptr),
    ⎡mem_interp m⎤ -∗ _at p (tblockR ty (cQp.mut 1)) -∗
    [| exists m', mem_free_obj σ m ty p m' |] ∗
    (∀ m', [| mem_free_obj σ m ty p m' |] ==∗ ⎡mem_interp m'⎤)

  (** The start of the construction of an object of a class of
      [struct_fields] ([Aopen_struct], [wp_ctor]): the storage becomes the
      padding ([struct_padding], which [structR] is) and the fields
      ([fld_opened]): an uninitialized object for a scalar field (as
      [mem_interp_alloc]), and a kept block (as [mem_interp_alloc_obj]) with
      its [type_ptr] for a class field. Why a model can satisfy it: the
      model splits the bytes of the block by the layout of [cls]; the bytes
      that no field covers and a ghost token for [(p, cls)] are the padding.
      A sound layout of [cls] (see [mem_interp_alloc_obj]) includes a sound
      layout of the class of each class field, at an aligned offset in the
      bounds; thus the bytes of a class field are the block that the model
      takes for [tblockR] of its class, and the model keeps it ([mem_interp
      m'] owns its [tblockR]). [struct_fields] requires distinct field names,
      thus the fields are disjoint. The axioms of [struct_padding] hold: it is
      fractional and timeless; [CFracValid0] holds because [tblockR (Tnamed
      cls) 1] is exclusive for a class of positive size
      ([tblockR_observe_frac_valid]; [struct_fields] requires [0 < s_size]),
      thus the model gives at most one token for [(p, cls)]; [type_ptr
      (Tnamed cls) p] holds as for [mem_interp_claim_obj]; the block is live
      ([struct_padding_live]). [type_ptr] of a class field holds for its
      aligned block, and agrees with [type_ptr_o_field_type_ptr]; it is
      persistent, thus the law moves no ownership for it.

      The base subobjects are as the class fields: the storage of each
      base becomes a kept block, with its [type_ptr]. Bases are potentially
      overlapping subobjects: the ABI can put a field of [cls] in the tail
      padding of a base. Thus the model takes for [tblockR (Tnamed c)] of a
      class [c] the bytes of the data size of [c] (not its full size), with
      the alignment of [c] and a ghost token for [(p, c)] (the token makes
      it exclusive also for a data size of zero; C++ puts no two subobjects
      of one class type at one address). [tblockR] of a class is abstract
      in BRiCk ([logic/heap_pred/block.v]) to permit this definition. The
      tail padding of a complete object (from its data size to its size)
      stays with the allocation, which [mem_interp] owns. [struct_fields]
      requires distinct bases, and the layout puts the bases and the fields
      at disjoint bytes in the data size of [cls]. [type_ptr] of a base
      agrees with [type_ptr_o_base]. *)
; mem_interp_open_struct : forall m cls st flds (p : ptr),
    (genv_tu σ).(types) !! cls = Some (Gstruct st) -> struct_fields st = Some flds ->
    ⎡mem_interp m⎤ -∗ _at p (tblockR (Tnamed cls) (cQp.mut 1)) -∗
    [| exists m', mem_open_struct σ m cls p m' |] ∗
    (∀ m', [| mem_open_struct σ m cls p m' |] ==∗
       ⎡mem_interp m'⎤ ∗ p |-> structR cls (cQp.mut 1) ∗
       ([∗ list] f ∈ flds, fld_opened σ cls p f) ∗
       [∗ list] b ∈ st.(s_bases), type_ptr (Tnamed b.1) (p ,, o_base σ cls b.1))

  (** The end of the object at the end of its destructor ([Aclose_struct],
      [wp_dtor]): the inverse of [mem_interp_open_struct]. The scalar fields
      can hold any value, and can be <<const>>. The program gives the
      storage of each class field ([fld_closed]): the destructor of the
      field gave it back ([wp_destructor]). The model joins the bytes of
      the fields and of the padding to the block again; the token of
      [(p, cls)] ends. The law takes the full [tblockR] of each class field,
      thus the machine does not keep the block of a class field at this
      point (two full fragments of an exclusive block are not valid). The
      same holds for the storage of each base, which the destructor of the
      base gives back. *)
; mem_interp_close_struct : forall m cls st flds (p : ptr),
    (genv_tu σ).(types) !! cls = Some (Gstruct st) -> struct_fields st = Some flds ->
    ⎡mem_interp m⎤ -∗ p |-> structR cls (cQp.mut 1) -∗
    ([∗ list] f ∈ flds, fld_closed σ cls p f) -∗
    ([∗ list] b ∈ st.(s_bases), _at (p ,, o_base σ cls b.1) (tblockR (Tnamed b.1) (cQp.mut 1))) -∗
    [| exists m', mem_close_struct σ m cls p m' |] ∗
    (∀ m', [| mem_close_struct σ m cls p m' |] ==∗
       ⎡mem_interp m'⎤ ∗ _at p (tblockR (Tnamed cls) (cQp.mut 1)))

  (** An identity change ([Aident]): the step writes the dynamic type
      ([mem_derivation]) of the object of class [cls] at [p] and of its base
      subobjects. The law takes the full tokens before the change
      ([ident_pre]) and gives the tokens after the change ([ident_post]).
      For [IOinit] the machine can also loop at this step, thus the law
      applies only when [mem_identity] holds. For [IOrevert] and [IOsettle]
      the machine has no step if [mem_identity] has no result, and the next
      law [mem_interp_identity_exists] gives a result.

      Why a memory model can satisfy this law, with the model of
      [mem_interp_derivation] (the map [vt] and the view camera):
      - The memory also has a set [iss] of the pairs [(p, cls)] for which
        the logic has the token of [cls] itself ("issued" tokens), and
        [mem_interp m] owns the authoritative part of [iss] too. A new full
        fragment at [(p, cls)] is valid only if [(p, cls)] is not in [iss];
        then the model can add it to [iss] and create the fragment.
      - [IOinit]: [mem_identity] holds only if [(p, cls)] is not in [iss].
        The step adds [(p, cls)] to [iss] and sets [vt] for [p] (if [cls]
        has virtual functions) and for each base subobject with virtual
        functions, with the paths of [derivationsR tu true cls [cls]]. The
        logic gives the full fragments of the bases (path [nil]); the model
        changes them to the new paths together with [●]: a full fragment
        excludes all other fragments at its pointer, thus this is a
        frame-preserving update, and the view relation holds for the new
        [vt]. The new fragment of [cls] itself (if [cls] has virtual
        functions) comes from [iss]. No ownership is duplicated: the law
        takes the tokens of the bases and gives one token for each
        subobject.
      - [IOrevert]: the inverse. [mem_identity] holds if [(p, cls)] is in
        [iss] or [cls] has no virtual functions (else no step: for example
        after the end of the lifetime). The logic gives the full fragment of
        [cls] itself back; the step removes [(p, cls)] from [iss], and the model
        changes the fragments of the bases to the path [nil] (as
        [derivationR_forget]). The step can keep or remove the entries of
        [vt]: the view relation does not constrain the path [nil].
      - [IOsettle]: as [IOinit], for the base [cls] at [p], with the token
        of [cls] itself in the logic (the [true] of [unsettledR]); [iss]
        does not change. [mem_identity] holds if [(p, cls)] is in [iss] or
        [cls] has no virtual functions (else no step).
      - Fuel: the tokens use the fuel of [derivationsR] for [genv_tu σ];
        without enough fuel they are an [ERROR] ([False]), and the law holds
        trivially. *)
; mem_interp_identity : forall m op cls (p : ptr) m',
    mem_identity σ m op cls p m' ->
    ⎡mem_interp m⎤ -∗ ident_pre (genv_tu σ) op cls p ==∗
    ⎡mem_interp m'⎤ ∗ ident_post (genv_tu σ) op cls p

  (** The steps [IOrevert] and [IOsettle] exist when the program has the
      tokens before the change. Why the model of [mem_interp_identity]
      satisfies it: [ident_pre] has the full fragment of [cls] itself at
      [p] if [cls] has virtual functions ([derivationsR tu true],
      [unsettledR tu true]); the model creates such a fragment only with
      [(p, cls)] in [iss], and [mem_interp m] owns [● iss], thus [(p, cls)]
      is in [iss], and [mem_identity] has a result. The law moves no
      ownership. *)
; mem_interp_identity_exists : forall m op cls (p : ptr),
    op <> IOinit ->
    ⎡mem_interp m⎤ -∗ ident_pre (genv_tu σ) op cls p -∗
    [| exists m', mem_identity σ m op cls p m' |]

  (** A new-expression creates an object of the scalar type [aty] in the
      storage at [s] ([Anew], [wp_operand_new_storage],
      [wp_operand_non_allocating_new_storage]). The allocation function
      gave the pointer [ps] to that storage ([same_storage s ps]): [ps] is
      [s], or [ps] points to an object that was in the storage before. The
      program gives the storage ([blockR] of the size of [aty] at [s],
      aligned for [aty]); it gets an uninitialized object at [pobj],
      [provides_storage s pobj aty] and the full new token of the object.
      The step can also loop (as [Aalloc]), thus the law has no existence
      part.

      The law is an assumption on the memory model: [StateInterp] has no
      instance yet. The law for [s = ps] ([same_storage_refl]) is the
      law that the model had before [same_storage]; the case with
      [provides_storage s ps _] is a stronger assumption.

      Why a memory model can satisfy this law:
      - [mem_interp m] has a ghost map [nt] of the new objects: from
        [pobj] to the record [d = new_token.mk aty s 0] and a state (live
        or ended). [nt] is ghost state, not a part of the memory [m]:
        [mem_new_obj] does not know [s], and the update of the law
        chooses the record. [mem_interp m] owns the authoritative part of
        [nt]. [new_token.R q
        d] at [pobj] is a fragment with the fraction [q] and an agreement
        on [d] at [pobj], together with the persistent
        [provides_storage d.(storage_ptr) pobj d.(alloc_ty)], the fact that
        [size_of d.(alloc_ty)] exists, and [d.(overhead) = 0] for a type
        that is not an array. These give [Observe_provides_storage],
        [Observe_type_size] and [new_token_non_array_0_overhead]; the
        fraction and the agreement give [R_frac] and [R_agree].
      - [mem_new_obj σ m aty ps pobj m'] holds only if [pobj] has the
        address of [ps] and a new allocation ID (thus [pobj] is not in
        [nt]: the full token is new, and two full tokens at one pointer do
        not occur). The update adds [pobj] to [nt] (live), with the
        storage [s] of the law. [same_storage s ps]
        gives that [ps] has the address of [s]: [ps] is [s], or
        [provides_storage s ps _] holds, which the model made true only
        for an object at the address of [s]
        ([provides_storage_same_address]). The storage [s] is the pointer
        at which the program owns the bytes. It is not a function of
        [ps]: for <<int *p = new int; new (p) int;>>, the bytes of the
        first object are a [blockR] at [p] ([implicit_destruct_int]) and
        also, after [end_provides_storage], a [blockR] at the storage of
        [p]. The second new-expression can use one or the other as [s].
        The model makes
        [provides_storage s pobj aty] true for this pair. This agrees with
        [provides_storage_same_address] and with the validity and the
        non-null axioms: [blockR] of a positive size gives a valid [s]
        that is not null ([nullptr_blockR]), and a scalar has a positive
        size.
      - The bytes of [blockR] become the object at [pobj] ([tptstoR] with
        [Vundef], as for [mem_interp_alloc]). The law takes [alignedR] for
        [aty] at [s], and [pobj] has the address of [s], thus [pobj] is
        aligned and [tptsto_type_ptr] holds. No ownership is duplicated:
        the law takes the bytes and gives one object. An object that was
        at [ps] before owns none of these bytes: the program gave them
        back to [s] ([end_provides_storage], [end_destroyed_storage]).
        These two axioms are the only source of a [blockR] at [s] when
        [ps] is not [s], and the model admits them
        ([unsupported_sound.v]). Thus the model gives no evidence for
        that case.
      - The axiom [end_provides_storage] (a ghost update from the object
        back to [blockR]) agrees: it does not change [nt], and the object
        stays live in [nt]. The axiom [end_destroyed_storage] takes the
        full token: a model can mark the object as ended in [nt]. The
        machine does not run delete-expressions yet: the map [nt] is for
        a future law that gives the storage back at a delete-expression. *)
; mem_interp_new_obj : forall m aty ty c s ps pobj m' sz al,
    mem_new_obj σ m aty ps pobj m' ->
    scalar_type aty = Some (ty, c) -> size_of σ aty = Some sz -> align_of aty = Some al ->
    ⎡mem_interp m⎤ -∗ same_storage s ps -∗
    _at s (blockR sz (cQp.mut 1)) -∗ _at s (alignedR al) ==∗
    ⎡mem_interp m'⎤ ∗ provides_storage s pobj aty ∗ pobj |-> tptstoR ty (cQp.mut 1) Vundef ∗
    _at pobj (new_token.R 1 (new_token.mk aty s 0))

  (** A load of the bit-field [f] of a run gives the value of the field in
      the run predicate ([bitfieldsR]). Any fraction is sufficient. This is
      the analog of [mem_interp_load] for a bit-field.

      Why a memory model can satisfy this law and the next one, together
      with the axioms of [bitfieldsR] ([logic/bitfield.v]):
      - The memory has a partial map [bf] from triples [(p, cls, run)] to
        pairs [(cs, mm)]: the <<const>> flags and the values of the fields of
        the run. [mem_bf_load σ m p cls run f z] is
        [exists cs mm, bf m !! (p, cls, run) = Some (cs, mm) /\ mm !! f = Some z].
        Thus the relation is deterministic.
      - [mem_interp m] owns the authoritative part [● bf m] of a view camera.
        The fragment at [(p, cls, run)] is a fraction and an agreement on a
        pair [(cs, mm)]. The view relation: each fragment agrees with
        [bf m]. [p |-> bitfieldsR cls run q cs mm] is the fragment
        [(q, (cs, mm))] at [(p, cls, run)] with the pure fact
        [bitfield.wf (genv_tu σ) cls run cs mm].
      - [bitfieldsR_timeless]: the camera is discrete.
        [bitfieldsR_fractional], [bitfieldsR_frac_valid]: the fraction.
        [bitfieldsR_agree]: the agreement. [bitfieldsR_wf]: the pure fact.
      - The map [bf] is separate from the bytes of the objects. No axiom
        relates [bitfieldsR] to the bytes, to [anyR] or to [tblockR], and
        no law of this class creates or deletes a run. Thus the machine
        cannot create an object with bit-fields, and the program can only
        use the runs that it has at the start.
      - This law: the fragment agrees with [bf m], thus [mm !! f = Some z]
        gives the load of [z], and only of [z]. *)
; mem_interp_bf_load : forall m (p : ptr) (cls : globname) (run : ident) (q : Qp)
      (cs : gmap ident bool) (mm : gmap ident Z) (f : ident) (z : Z),
    mm !! f = Some z ->
    ⎡mem_interp m⎤ -∗ p |-> bitfieldsR cls run q cs mm -∗
    [| (exists z', mem_bf_load σ m p cls run f z') /\
       (forall z', mem_bf_load σ m p cls run f z' -> z' = z) |]

  (** A store to the bit-field [f] of a run needs the full run ([q = 1]), a
      field that is not <<const>> and a value in the range of the field. The
      run predicate then has the new value. This is the analog of
      [mem_interp_store] for a bit-field; the machine reduces the value to
      the width of the field before the store ([bitfield.trunc]).

      Why the model of [mem_interp_bf_load] satisfies it:
      [mem_bf_store σ m p cls run f z m'] holds when
      [bf m !! (p, cls, run) = Some (cs, mm)] and [m'] is [m] with
      [bf m' !! (p, cls, run) = Some (cs, <[f := z]> mm)]. The full fragment
      excludes other fragments at [(p, cls, run)], thus the model updates
      [●] and [◯] together (a frame-preserving update). The new values are
      well formed ([bitfield.wf]): [f] is in [dom cs] (its flag is
      [Some false]), and [z] is in the range of the description of [f]. The
      flags do not change. The law moves no ownership. *)
; mem_interp_bf_store : forall m (p : ptr) (cls : globname) (run : ident)
      (cs : gmap ident bool) (mm : gmap ident Z) (f : ident) (info : BitfieldInfo) (z : Z),
    cs !! f = Some false ->
    bitfield_lookup (genv_tu σ) cls f = Some info ->
    bitfield.in_range info.(bf_signed) info.(bf_width) z ->
    ⎡mem_interp m⎤ -∗ p |-> bitfieldsR cls run 1 cs mm -∗
    [| exists m', mem_bf_store σ m p cls run f z m' |] ∗
    (∀ m', [| mem_bf_store σ m p cls run f z m' |] ==∗
       ⎡mem_interp m'⎤ ∗ p |-> bitfieldsR cls run 1 cs (<[f := z]> mm))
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
