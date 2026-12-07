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
