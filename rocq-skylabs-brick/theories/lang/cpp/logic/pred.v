(*
 * Copyright (c) 2020-2023 BlueRock Security, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)
(** This file defines the core logic (called [mpred]) that we use
    for C++.

    Known issues:
    - currently the logic is sequentially consistent
    - the memory model is simplified from the standard C++ memory
      model.
 *)
Require Import elpi.apps.locker.locker.
Require Export skylabs.prelude.addr.

Require Export skylabs.iris.extra.bi.prelude.
Require Export skylabs.iris.extra.bi.observe.
Require Export skylabs.iris.extra.bi.spec.knowledge.
Require Export skylabs.lang.cpp.reserved_notation.
Require Export skylabs.lang.cpp.logic.mpred.
Require Export skylabs.lang.cpp.logic.rep.
(** ^^ Delicate; export types and canonical structures (CS) for [monPred], [mpred] and [Rep].
Export order can affect CS inference. *)

Require Import skylabs.prelude.bytestring.

Require Export skylabs.lang.cpp.algebra.cfrac.
Require Export skylabs.lang.cpp.bi.cfractional.

Require Export iris.base_logic.lib.iprop.
(* TODO: ^^ only needed to export uPredI, should be removed. *)
Require Import iris.bi.lib.fractional.
Require Import skylabs.iris.extra.proofmode.proofmode.

Require Import skylabs.iris.extra.bi.na_invariants.
Require Import skylabs.iris.extra.bi.cancelable_invariants.
Export ChargeNotation.
Require Import skylabs.lang.cpp.bi.cfractional.

Require Import skylabs.lang.cpp.syntax.
Require Import skylabs.lang.cpp.semantics.values.
Require Import skylabs.lang.cpp.semantics.subtyping.
Require Import skylabs.lang.cpp.semantics.sub_module.

#[local] Set Printing Coercions.

Variant validity_type : Set := Strict | Relaxed.

Implicit Types (vt : validity_type) (σ : genv).
Implicit Types (n : N) (z : Z).

(* Namespace for the invariants of the C++ abstraction's ghost state. *)
Definition pred_ns : namespace := nroot .@@ "skylabs" .@@ "lang" .@@ "cpp_logic".

(* Used by [has_type_prop_has_type_noptr]. No theory. *)
Definition nonptr_prim_type (ty : type) : bool :=
  match drop_qualifiers ty with
  | Tfloat_ _ | Tchar_ _ | Tvoid | Tbool | Tenum _ | Tnum _ _ => true
  | Tnullptr | Tptr _ | Tref _ | Trv_ref _ | _ => false
  end.

Lemma nonptr_prim_type_erase_qualifiers : forall (ty : type),
    nonptr_prim_type ty = nonptr_prim_type (erase_qualifiers ty).
Proof. induction ty; simpl; eauto. Qed.

(**
[CPP_LOGIC] takes the definitions of [Rep] for its pointer type as the
parameter [RD] (see [REP_DEFS] in [rep_defs.v]). Thus it can declare a
predicate as a representation predicate, and state laws with [|->].

A predicate [fooR] that is a [Rep] has its laws on the [Rep] when that is
possible. A law that also needs the pointer [p], for example for a predicate
that is not a [Rep], is on [p |-> fooR ...]; its name starts with [_at_].
*)
Module Type CPP_LOGIC
  (Import P : PTRS_INTF)
  (Import INTF : VALUES_INTF_FUNCTOR P)
  (Import CC : CPP_LOGIC_CLASS)
  (Import RD : REP_DEFS P CC).

  Implicit Types (p : ptr).

  Section with_cpp.

    (**
      [p |-> _validR vt] is a persistent assertion that [p] is a _valid pointer_
      (see [svalidR] and [validR] below), that is:
      - [p] can point to a function or a (possibly dead) object [o]
      - if [vt = Relaxed], [p] can be nullptr, or past-the-end of a (possibly dead) object [o].
      In particular, [p |-> _validR vt] prevents producing [p] by incrementing
      past-the-end pointers into overflow territory.

      Our definition of validity includes all cases in which a pointer is not
      an _invalid pointer value_ in the sense of the standard
      (<https://eel.is/c++draft/basic.compound#3.1>), except that our concept
      of validity survives deallocation; a pointer is only valid according to
      the standard (or "standard-valid") if it is _both_ valid ([p |-> _validR
      vt]) and live ([p |-> liveR]); we require both where needed (e.g.
      [eval_ptr_eq]).

      When the duration of a region of storage ends [note 1], contained objects [o] go
      from live to dead, and pointers to such objects become _dangling_, or
      _invalid pointer values_ (<https://eel.is/c++draft/basic.compound#3.1>);
      this is called _pointer zapping_ [note 1].
      In our semantics, that only consumes the non-persistent predicate
      [p |-> liveR], not the persistent predicate [p |-> _validR vt].

      The [mpred] predicates [_valid_ptr], [valid_ptr] and [strict_valid_ptr]
      are sealed definitions after the module declarations ([_valid_ptr vt p]
      is [p |-> _validR vt]), with the laws of the old parameters.

      Following Cerberus, [live_alloc_id] tracks liveness per allocation
      ID (see comments for [ptr]), and [liveR] is derived from it. Hence,
      a pointer [p] past-the-end of [o] also becomes dangling when [o] is
      deallocated.

      It's implementation-defined whether invalid pointer values are
      (non-copyable) trap representations. Instead, we restrict to
      implementations where dangling pointers are not trap representations
      (which is allowed, since this choice is implementation-defined) and
      pointer zapping does not actually clear pointers.

      [Note 1]. See https://eel.is/c++draft/basic.stc.general#4 and
      https://eel.is/c++draft/basic.compound#3.1 for C++, and
      http://www.open-std.org/jtc1/sc22/wg14/www/docs/n2369.pdf for
      discussion in the context of the C standard.
    *)
    Parameter _validR : forall `{cpp_logic} (vt : validity_type), Rep.
    (* strict validity (not past-the-end) *)
    Notation svalidR := (_validR Strict).
    (* validity (past-the-end allowed) *)
    Notation validR := (_validR Relaxed).

  Section with_cpp_logic.
    Context `{cpp_logic} {σ}.

    #[global] Declare Instance _validR_persistent : forall vt, Persistent (_validR vt).
    #[global] Declare Instance _validR_affine : forall vt, Affine (_validR vt).
    #[global] Declare Instance _validR_timeless : forall vt, Timeless (_validR vt).

    Axiom _at_validR_nullptr : |-- nullptr |-> validR.
    Axiom _at_svalidR_nullptr : nullptr |-> svalidR |-- False.
    Axiom svalidR_validR : svalidR |-- validR.

  End with_cpp_logic.

    (**
    [has_type v ty] is an approximation in [mpred] of "[v] is an initialized value
    of type [t]." This is intended to be preserved by the C++ type system.
    TODO: include in [primR].
    TODO: refine for which types https://bedrocksystems.atlassian.net/browse/FM-3760
    *)
    Parameter has_type : ∀ `{cpp_logic} {σ}, val -> type -> mpred.

    (**
       [p |-> reference_toR ty] states that the location [p] stores a value of type [ty].
       The [mpred] [reference_to ty p] is a sealed definition after the module
       declarations. It is [p |-> reference_toR ty], with the laws of the old
       parameter.
       Being a reference is stronger than being a pointer because pointers allow
       past-the-end pointers while references do not.

       This should be thought of as closely related to [has_type (Vref p) (Tref ty)]
       except that it holds on types that are not valid C++ types. For example,
       if
       <<
       struct C { int& r; } x;
       >>
       then [(x ., ``::C::r``) |-> reference_toR (Tref Tint)].

       In the future, [has_type (Vref (x ., ``::C::r``)) (Tref (Tref Tint))]
       may not hold since [Tref (Tref Tint)] is not a valid C++ type. The
       current blocker to this is that we use [tptstoR] to represent
       ownership of references. This would need to change.

       Note that the following code is (currently?) legal according to our
       semantics:
       <<
       { long x; *static_cast<int*>(&x); }
       >>
       because [reference_toR] only guarantees alignment, not anything
       about the dynamic type of the object. Requiring a property of the dynamic
       type of the object would require us to carry type information in
       [svalidR] (which would make it something like a pre-construction
       state of [type_ptrR]).
     *)
    Parameter reference_toR : forall `{cpp_logic} {σ : genv} (ty : Rtype), Rep.

    Section with_genv.
      Context `{cpp_logic} {σ}.

      #[global] Declare Instance has_type_knowledge : Knowledge2 has_type.
      #[global] Declare Instance has_type_timeless : Timeless2 has_type.

      Axiom has_type_has_type_prop : ∀ v ty, has_type v ty |-- [| has_type_prop v ty |].

      Axiom has_type_prop_has_type_noptr : ∀ v ty,
        nonptr_prim_type ty ->
        [| has_type_prop v ty |] |-- has_type v ty.

      (* [has_type] is independent of qualifiers.
         This allows casting betweeen [const] and non-[const].
         *)
      Axiom has_type_erase_qualifiers : ∀ ty v,
        has_type v ty -|- has_type v (erase_qualifiers ty).

      (** An under-aligned object holds the values of its underlying type.
          (The alignment is a property of the object, not of its values.) *)
      Axiom has_type_realigned : ∀ n ty v,
        has_type v (Trealigned n ty) -|- has_type v ty.

      (* Internal statements: *)
      Axiom has_type_nullptr' : ∀ p,
        has_type (Vptr p) Tnullptr -|- [| p = nullptr |].
      Axiom _at_has_type_ptr' : ∀ (p : ptr) ty,
        has_type (Vptr p) (Tptr ty) -|-
        p |-> validR ** [| aligned_ptr_ty ty p |].

      (* These two definitions are needed because of [tptsto_has_type] *)
      Axiom _at_has_type_ref' : ∀ (p : ptr) ty,
        has_type (Vref p) (Tref ty) |-- p |-> reference_toR ty.
      Axiom _at_has_type_rv_ref' : ∀ (p : ptr) ty,
        has_type (Vref p) (Trv_ref ty) |-- p |-> reference_toR ty.

      #[global] Declare Instance reference_toR_knowledge : Knowledge1 reference_toR.
      #[global] Declare Instance reference_toR_timeless : Timeless1 reference_toR.

      (* NOTE: this is almost derivable from [_at_reference_toR_intro] and
         [_at_reference_toR_elim] except for the issue with non-standard types. *)
      Axiom reference_toR_erase : forall ty,
          reference_toR ty -|- reference_toR (erase_qualifiers ty).

      (** The introduction and elimination forms are not the same
          to avoid using [has_type] as types that are not C++ types.
          In practice, the only way to prove a [reference_toR] is to have
          a [tptstoR] assertion.

          **A note on 0-sized objects**
          0-sized objects are problematic from the point of view of C++ (they are not
          permitted by the standard, but they are supported by standard compilers).
          The problem with 0-sized objects is that they do not have a unique identity
          but the BRiCk semantics will give them an identity using
          [structR]/[unionR].

          Mitigation: We currently address this by forbidding reasoning about
                      constructors of 0-sized objects.
       *)
      Axiom _at_reference_toR_intro : forall ty (p : ptr),
          p |-> svalidR |-- has_type (Vptr p) (Tptr ty) -* p |-> reference_toR ty.
      Axiom _at_reference_toR_elim : forall ty (p : ptr),
          p |-> reference_toR ty |--
            [| aligned_ptr_ty ty p |] ** [| p <> nullptr |] **
            p |-> validR ** if zero_sized_array ty then emp else p |-> svalidR.

    End with_genv.

    Parameter has_type_or_undef : forall `{cpp_logic} {σ}, val -> type -> mpred.
    Axiom has_type_or_undef_unfold : forall `{cpp_logic} {σ},
        @has_type_or_undef _ _ _ _ = funI v ty => has_type v ty \\// [| v = Vundef |].

    (** Formalizes the notion of "provides storage",
    http://eel.is/c++draft/intro.object#def:provides_storage *)
    Parameter provides_storage :
      forall `{cpp_logic} {σ} (storage : ptr) (object : ptr) (object_type : Rtype), mpred.

  Section with_cpp_logic.
    Context `{cpp_logic} {σ}.

    #[global] Declare Instance provides_storage_persistent :
      forall storage_ptr obj_ptr ty,
      Persistent (provides_storage storage_ptr obj_ptr ty).
    #[global] Declare Instance provides_storage_affine :
      forall storage_ptr obj_ptr ty,
      Affine (provides_storage storage_ptr obj_ptr ty).
    #[global] Declare Instance provides_storage_timeless :
      forall storage_ptr obj_ptr ty,
      Timeless (provides_storage storage_ptr obj_ptr ty).
  End with_cpp_logic.

    (** *** Typed points-to predicate.
    Fact [p |-> tptstoR ty q v] asserts the following things:
    1. Pointer [p] points to value [v].
    2. We have fractional ownership [q] (in the separation logic sense).
    3. Pointer [p] points to a memory location with C++ type [ty].
    However:
    1. Value [v] need not be initialized.
    2. Hence, [v] might not satisfy [has_type_prop ty v].

    [tptstoR] is only used to represent memory cells that contain
    values representable as a single [val]. This includes:
    - value types (see [is_value_type]), and
    - reference types. Note that all gl-values, i.e. x-values ([Trv_ref])
      and l-values ([Tref]), are represented using [Tref].
    These requirements justify the axiom [tptstoR_heap_type].

    We use this predicate both for pointers to actual memory and for pointers to
    C++ locations that are not stored in memory (as an optimization).

    The theory of [tptstoR] is in [heap_pred/tptsto.v].
    *)
    Parameter tptstoR : forall `{Σ : cpp_logic} {σ : genv}
      (ty : Rtype) (q : cQp.t) (v : val), Rep.

  Section with_cpp_logic.
    Context `{cpp_logic} {σ}.

    #[global] Declare Instance tptstoR_heap_type
      : forall (ty : Rtype) (q : cQp.t) (v : val),
        Observe [| is_heap_type ty |] (tptstoR ty q v).

    (** The points-to of [Trealigned n ty] is that of [ty] when the pointer
        has both alignments, as for [type_ptr_realigned]. For instance, an
        <<int>> can be read through a 32-aligned <<X32*>>, with
        <<typedef int X32 __attribute__((aligned(32)))>>, and a variable of
        type <<X32>> through an <<int*>>. [is_heap_type (Trealigned n ty)]
        restricts [ty] to the scalar types [Trealigned] can wrap. *)
    Axiom _at_tptstoR_realigned : forall {σ} n ty q p v,
      [| aligned_ptr_ty ty p |] ** p |-> tptstoR (Trealigned n ty) q v -|-
      [| aligned_ptr_ty (Trealigned n ty) p /\ is_heap_type (Trealigned n ty) |] **
        p |-> tptstoR ty q v.

    #[global] Declare Instance tptstoR_timeless : forall {σ} ty q v,
      Timeless (tptstoR ty q v).
    #[global] Declare Instance tptstoR_cfractional : forall {σ} ty,
      CFractional1 (tptstoR ty).

    #[global] Declare Instance tptstoR_cfrac_valid : forall {σ} ty,
      CFracValid1 (tptstoR ty).

    #[global] Declare Instance tptstoR_welltyped : forall {σ} ty q v,
      Observe (pureR (has_type_or_undef v ty)) (tptstoR ty q v).

    #[global] Declare Instance tptstoR_reference_toR : forall {σ} ty q v,
      Observe (reference_toR ty) (tptstoR ty q v) | 100.

    (**
    NOTE: We'll eventually need the stronger [tptstoR_learn : ∀ {σ} ty
    q1 q2 v1 v2, <absorb> (tptstoR ty q1 v1) //\\ <absorb> (tptstoR
    ty q2 v2) |-- [! v1 = v2 !]] but setting up the proof in
    [simple_pred] now would be a bit of a digression.
    *)
    #[global] Declare Instance tptstoR_agree : forall {σ} ty q1 q2 v1 v2,
      Observe2 [| v1 = v2 |]
               (tptstoR ty q1 v1)
               (tptstoR ty q2 v2).

    End with_cpp_logic.

    (** The allocation is alive. Neither persistent nor fractional.
      See https://eel.is/c++draft/basic.stc.general#4 and
      https://eel.is/c++draft/basic.compound#3.1.
    *)
    Parameter live_alloc_id : forall `{cpp_logic},
      alloc_id -> mpred.

  Section with_cpp_logic.
    Context `{cpp_logic} {σ}.

    #[global] Declare Instance live_alloc_id_timeless : forall aid, Timeless (live_alloc_id aid).

    Axiom _at_validR_alloc_id : forall (p : ptr),
      p |-> validR |-- [| is_Some (ptr_alloc_id p) |].

    (** This pointer is from a live allocation; this does not imply
    [_validR], because even overflowing offsets preserve the allocation ID.
    *)
    Definition liveR : Rep :=
      as_Rep (fun p => default False%I (live_alloc_id <$> ptr_alloc_id p)).

    (** We consider [nullptr] as live, following Krebbers, as a way to
    simplify stating rules for pointer comparison. *)
    Axiom _at_liveR_nullptr : |-- nullptr |-> liveR.

    Axiom tptstoR_live : forall {σ} ty (q : cQp.t) v,
      tptstoR ty q v |-- liveR ** True.

    (** Two [tptstoR] facts at the same address own the same bytes, so their
        fractions add up to at most 1.
        - [tptstoR] is for scalar objects. They have a non-zero size and are
          not bit-fields, and a scalar is not nested within another scalar.
          Two such objects whose lifetimes overlap occupy disjoint bytes
          (https://eel.is/c++draft/intro.object#10).
        - Potentially non-unique objects (10.4) can share storage: elements of
          string literals and of <<std::initializer_list>> backing arrays.
          Their rules must give fractions from a pool, as [wp_lval_string]
          does, so that two of them at one address also have fractions that
          add up to at most 1.
        - Placement [new] consumes the ownership of the storage, so the
          storage and the new object do not both have [tptstoR]. *)
    Axiom _at_tptstoR_same_address_frac : forall {σ} ty1 ty2 q1 q2 p1 p2 v1 v2,
      same_address p1 p2 ->
      Observe2 [| (cQp.frac q1 + cQp.frac q2 ≤ 1)%Qp |]
        (p1 |-> tptstoR ty1 q1 v1) (p2 |-> tptstoR ty2 q2 v2).

  End with_cpp_logic.

    (** [p |-> derivationR this mdc q] states that [p] is a pointer to a (live)
        object of type [this] that is part of an object that can be reached
        using the *path* [mdc]. The ownership [derivationR] is only exposed to
        the program for an object of class <<C>> if <<C>> has <<virtual>>
        methods (or base classes, which are not currently supported).
        - if [mdc = []] then the derivation of this object is not initialized yet,
          e.g. because its base classes are still being constructed.
        - otherwise, [mdc] is the *path* from the most derived class to this
          object. For example, suppose you have:
          <<
          struct A { virtual int f() { return 0; } };
          struct B : public A { virtual int f() { return 1; } };
          struct C : public A { };
          struct D : public B, public C { };

          int doA(A* a) { return a->f(); }
          int test() {
              D d;
              return doA(static_cast<B*>(&d)) /* = 1 */
                   + doA(static_cast<C*>(&d)) /* = 0 */;
          }
          >>
          for a fully constructed object of type `D` (at pointer [d]), you would
          have:
          [[
          (d ., _base "::B") |-> derivationR "::B" ["::D","::B"] 1 **
          (d ,, _base "::B" ,, _base "::A") |-> derivationR "::A" ["::D","::B","::A"] 1 **
          (d ,, _base "::C" ,, _base "::A") |-> derivationR "::A" ["::D","::C","::A"] 1
          ]]
          in the partially constructed state, where "::D" has not yet been constructed
          but the base classes have been, you have the following:
          [[
          (d ., _base "::B") |-> derivationR "::B" ["::B"] 1 **
          (d ,, _base "::B" ,, _base "::A") |-> derivationR "::A" ["::B","::A"] 1 **
          (d ,, _base "::C" ,, _base "::A") |-> derivationR "::A" ["::C","::A"] 1
          ]]
          Note that you do not get [d |-> derivationR "::D" [] 1] at this point, you
          get [d |-> derivationR "::D" ["::D"] 1] when you update all the other paths
          (but not atomically).

        [derivationR] is primarily used to dispatch <<virtual>> function calls.
        Compilers can use the ownership here to represent dynamic dispatch
        tables.
     *)
    Parameter derivationR : forall `{Σ : cpp_logic} {σ : genv}
        (cls : globname) (mdc : list globname), cQp.t -> Rep.

  Section with_cpp_logic.
    Context `{cpp_logic} {σ}.

    #[global] Declare Instance derivationR_cfractional : forall cls mdc,
      CFractional (derivationR cls mdc).
    #[global] Declare Instance derivationR_cfrac_valid : forall cls mdc,
      CFracValid0 (derivationR cls mdc).
    #[global] Declare Instance derivationR_timeless : forall cls mdc q,
      Timeless (derivationR cls mdc q).
    #[global] Declare Instance derivationR_strict_valid : forall cls mdc q,
      Observe svalidR (derivationR cls mdc q).
    #[global] Declare Instance derivationR_agree : forall cls1 cls2 q1 q2 mdc1 mdc2,
      Observe2 [| mdc1 = mdc2 /\ cls1 = cls2 |]
        (derivationR cls1 mdc1 q1) (derivationR cls2 mdc2 q2).

    (** this allows you to forget an object derivation, necessary for doing
        placement [new] over an existing object.
     *)
    Axiom derivationR_forget : forall σ mdc this,
        derivationR this mdc 1$m |-- |={↑pred_ns}=> derivationR this nil 1$m.

  End with_cpp_logic.

    (** the pointer points to the code

      note that in the presence of code-loading, function calls will
      require an extra side-condition that the code is loaded.
     *)
    Parameter func_atR : forall `{cpp_logic} {σ},
      Func -> Rep.
    Parameter method_atR : forall `{cpp_logic} {σ},
      Method -> Rep.
    Parameter ctor_atR : forall `{cpp_logic} {σ},
      Ctor -> Rep.
    Parameter dtor_atR : forall `{cpp_logic} {σ},
      Dtor -> Rep.


    Section with_genv.
      Context `{cpp_logic} {σ}.

      #[global] Declare Instance func_atR_persistent : forall f, Persistent (func_atR f).
      #[global] Declare Instance func_atR_affine : forall f, Affine (func_atR f).
      #[global] Declare Instance func_atR_timeless : forall f, Timeless (func_atR f).

      #[global] Declare Instance method_atR_persistent : forall f, Persistent (method_atR f).
      #[global] Declare Instance method_atR_affine : forall f, Affine (method_atR f).
      #[global] Declare Instance method_atR_timeless : forall f, Timeless (method_atR f).

      #[global] Declare Instance ctor_atR_persistent : forall f, Persistent (ctor_atR f).
      #[global] Declare Instance ctor_atR_affine : forall f, Affine (ctor_atR f).
      #[global] Declare Instance ctor_atR_timeless : forall f, Timeless (ctor_atR f).

      #[global] Declare Instance dtor_atR_persistent : forall f, Persistent (dtor_atR f).
      #[global] Declare Instance dtor_atR_affine : forall f, Affine (dtor_atR f).
      #[global] Declare Instance dtor_atR_timeless : forall f, Timeless (dtor_atR f).

      Axiom func_atR_live   : forall f,   func_atR f |-- liveR.
      Axiom method_atR_live : forall f, method_atR f |-- liveR.
      Axiom ctor_atR_live   : forall f,   ctor_atR f |-- liveR.
      Axiom dtor_atR_live   : forall f,   dtor_atR f |-- liveR.

      Axiom func_atR_svalidR : forall f, func_atR f |-- svalidR.
      Axiom method_atR_svalidR : forall f, method_atR f |-- svalidR.
      Axiom ctor_atR_svalidR : forall f, ctor_atR f |-- svalidR.
      Axiom dtor_atR_svalidR : forall f, dtor_atR f |-- svalidR.

    End with_genv.

    (** Code assertions are closed under [ObjValue_ler]: if [p] runs code
        described by [f'], it also runs code described by any [f ≤ f'].
        This is what lets a client weaken [denoteModule] to a [sub_module]
        (see [denoteModule_weaken]).
     *)
    Section with_cpp_logic.
      Context `{cpp_logic} {σ}.

      Axiom func_atR_mono : forall f f',
        ObjValue_ler (Ofunction f) (Ofunction f') ->
        func_atR f' |-- func_atR f.
      Axiom method_atR_mono : forall m m',
        ObjValue_ler (Omethod m) (Omethod m') ->
        method_atR m' |-- method_atR m.
      Axiom ctor_atR_mono : forall c c',
        ObjValue_ler (Oconstructor c) (Oconstructor c') ->
        ctor_atR c' |-- ctor_atR c.
      Axiom dtor_atR_mono : forall d d',
        ObjValue_ler (Odestructor d) (Odestructor d') ->
        dtor_atR d' |-- dtor_atR d.
    End with_cpp_logic.

  Section with_cpp_logic.
    Context `{cpp_logic} {σ}.

    Axiom _at_offset_pinned_ptr_pure : forall {o z va} {p : ptr},
      eval_offset σ o = Some z ->
      ptr_vaddr p = Some va ->
      (p ,, o) |-> validR |--
      [| 0 <= Z.of_N va + z |]%Z **
      [| ptr_vaddr (p ,, o) = Some (Z.to_N (Z.of_N va + z)) |].

    (** Recovering a source address requires source validity: cancellation can
        yield a valid destination even when the source address underflows. *)
    Axiom _at_offset_inv_pinned_ptr_pure : forall o z va (p : ptr),
      eval_offset σ o = Some z ->
      ptr_vaddr (p ,, o) = Some va ->
      p |-> validR |--
      [| 0 <= Z.of_N va - z |]%Z **
      [| ptr_vaddr p = Some (Z.to_N (Z.of_N va - z)) |].

    #[global] Declare Instance provides_storage_same_address : forall storage_ptr obj_ptr ty,
      Observe [| same_address storage_ptr obj_ptr |] (provides_storage storage_ptr obj_ptr ty).

    #[global] Declare Instance provides_storage_validR_storage_ptr :
      forall (storage_ptr obj_ptr : ptr) aty,
      Observe (storage_ptr |-> validR) (provides_storage storage_ptr obj_ptr aty).
    #[global] Declare Instance provides_storage_validR_obj_ptr :
      forall (storage_ptr obj_ptr : ptr) aty,
      Observe (obj_ptr |-> validR) (provides_storage storage_ptr obj_ptr aty).

    (** No object lives at [nullptr], so [nullptr] neither provides storage
        nor is provided storage. *)
    #[global] Declare Instance provides_storage_storage_ptr_not_null {storage_ptr obj_ptr aty} :
      Observe [| storage_ptr <> nullptr |] (provides_storage storage_ptr obj_ptr aty).
    #[global] Declare Instance provides_storage_obj_ptr_not_null {storage_ptr obj_ptr aty} :
      Observe [| obj_ptr <> nullptr |] (provides_storage storage_ptr obj_ptr aty).

  End with_cpp_logic.

    (**
    [exposed_aid aid] states that the storage instance identified by [aid] is
    "exposed" [1]. This enables int2ptr casts to produce pointers into this
    storage instance.

    [1] We use "exposed" in the sense defined by the N2577 draft C standard
    (http://www.open-std.org/jtc1/sc22/wg14/www/docs/n2577.pdf).
    See https://dl.acm.org/doi/10.1145/3290380 for an introduction.
    *)
    Parameter exposed_aid : forall `{cpp_logic}, alloc_id -> mpred.

  Section with_cpp_logic.
    Context `{cpp_logic} {σ}.

    #[global] Declare Instance exposed_aid_persistent : forall aid, Persistent (exposed_aid aid).
    #[global] Declare Instance exposed_aid_affine : forall aid, Affine (exposed_aid aid).
    #[global] Declare Instance exposed_aid_timeless : forall aid, Timeless (exposed_aid aid).

    Axiom exposed_aid_null_alloc_id : |-- exposed_aid null_alloc_id.

  End with_cpp_logic.

    (**
      [p |-> type_ptrR (σ := σ) ty] asserts that [p] points to
      a (possibly dead) object of type [ty] (in environment
      [σ]), as defined by https://eel.is/c++draft/basic.compound#3.1.

      This implies:
      - the pointer is strictly valid [type_ptrR_svalidR], and
        "p + 1" is also valid (while possibly past-the-end) [_at_type_ptrR_valid_plus_one].
      - the pointer is not (an offset of) null pointers [_at_type_ptrR_off_nonnull, type_ptr_nonnull]
      - the pointer is properly aligned [_at_type_ptrR_aligned_pure]

      [type_ptrR] is persistent and survives deallocation of the pointed-to
      object, like [_validR].

      The [mpred] [type_ptr ty p] is a sealed definition after the module
      declarations. It is [p |-> type_ptrR ty], with the laws of the old
      parameter.

      TODO: before a complete object is fully initialized,
      what [type_ptrR] facts are available? For now, we only use [type_ptrR]
      for fully initialized objects.
      Consider http://eel.is/c++draft/basic.memobj#basic.life, especially
      from http://eel.is/c++draft/basic.memobj#basic.life-1 to
      http://eel.is/c++draft/basic.memobj#basic.life-4.
     *)
    Parameter type_ptrR : forall `{cpp_logic} {σ : genv} (ty : Rtype), Rep.

  Section with_cpp_logic.
    Context `{cpp_logic} {σ}.

    #[global] Declare Instance type_ptrR_persistent : forall ty,
      Persistent (type_ptrR ty).
    #[global] Declare Instance type_ptrR_affine : forall ty,
      Affine (type_ptrR ty).
    #[global] Declare Instance type_ptrR_timeless : forall ty,
      Timeless (type_ptrR ty).

    Axiom type_ptrR_erase : forall ty,
        type_ptrR ty -|- type_ptrR (erase_qualifiers ty).

    Axiom _at_type_ptrR_aligned_pure : forall ty (p : ptr),
      p |-> type_ptrR ty |-- [| aligned_ptr_ty ty p |].

    (** [Trealigned n ty] only changes the alignment of [ty]: not its size
        ([size_of], [o_sub_realigned]) nor its values ([has_type_realigned]).
        So a pointer to an object of type [ty] that also has the alignment of
        [Trealigned n ty] points to an object of type [Trealigned n ty], and
        back. *)
    Axiom _at_type_ptrR_realigned : forall n ty (p : ptr),
      [| aligned_ptr_ty ty p |] ** p |-> type_ptrR (Trealigned n ty) -|-
      [| aligned_ptr_ty (Trealigned n ty) p |] ** p |-> type_ptrR ty.

    Axiom _at_type_ptrR_off_nonnull : forall ty (p : ptr) o,
      (p ,, o) |-> type_ptrR ty |-- [| p <> nullptr |].

    Axiom tptstoR_type_ptrR : forall ty q v,
      Observe (type_ptrR ty) (tptstoR ty q v).

    (* All objects in the C++ abstract machine have a size;
       but [size_of] is an approximation to that size and sometimes it is not
       (yet) defined for some objects.
     *)
    (*
    Axiom type_ptrR_size : forall ty,
      type_ptrR ty |-- [| is_Some (size_of σ ty) |].
    *)

    (**
    Recall that [type_ptrR] and [svalidR] don't include
    past-the-end pointers... *)
    Axiom type_ptrR_svalidR : forall ty,
      type_ptrR ty |-- svalidR.
    (** Hence they can be incremented into (possibly past-the-end) valid pointers. *)
    Axiom _at_type_ptrR_valid_plus_one : forall ty (p : ptr),
      p |-> type_ptrR ty |-- (p ,, o_sub σ ty 1) |-> validR.

    (* When [p] is a [ptr] to a C++ object of type [ty], [p] is /also/ a pointer
       to the "object representation" of [ty] - which consists of "the sequence
       of [sizeof(ty)] unsigned char objects taken up by the object of
       type [ty]" [1].

       Detailed Justification:
       a) From the comment above the axiomatization of [type_ptrR]:
          | [p |-> type_ptrR ty] asserts that [p] points to a (possibly dead) object of type [ty].
       b) In [basic.types.general#2] [1] the C++ Standard states that:
          | The object representation of a complete object type T is the sequence of N
          | unsigned char objects taken up by a non-bit-field complete object of type T,
          | where N equals sizeof(T).
          A potentially-overlapping subobject can take up fewer than [sizeof(T)] bytes.
          Thus [_at_type_ptrR_obj_repr_byte] requires [class_free_type ty]. An object of such
          a type owns [sizeof(T)] bytes at each position.
       d) (NOTE: the C++ Standard lacks language regarding this point) the "object representation"
          for an object pointed to by [ptr] [p] is /also/ accessible via [p].
       e) (a)+(b)+(d) implies that a (potentially dead) object representation for type [ty]
          exists at [ptr] [p]
       f) (a)+(c)+(e) implies that [(p .[ Tbyte ! i ]) |-> type_ptrR Tbyte] holds (regardless of whether
          not the object/"object representation" is alive)

       NOTE: There is no need to deal with past-the-end pointers explicitly since
       [type_ptrR] explicitly excludes them; validity of past-the-end pointers
       can be established using [_at_type_ptrR_valid_plus_one].

       [1] <https://eel.is/c++draft/basic.types.general#2>
     *)
    Section type_ptrR_object_representation.
      (* This section is intended to axiomatize a /sufficient/ and /sound/
         set of transport rules for [type_ptrR] facts which can be used to
         satisfy the preconditions required when using [ptr_congP] to
         transport other resources.
       *)

      (* The following [Axiom] reflects a trivially faithful encoding of
         the quote from the C++ standard above [Section type_ptrR_object_representation].

         NOTE: To practically use this [Axiom], [type_ptrR] must be [Persistent];
         a reasonable alternative axiomatization which sidestepts this issue
         could produce /all/ of the [type_ptrR] facts for the "object representation"
         at once:
         | ... ->
         |     p |-> type_ptrR ty
         | |-- [∗list] i ∈ seqN 0 (sizeof ty), (p .[ Tbyte ! i ]) |-> type_ptrR Tbyte
       *)
      Section conservative.
        Axiom _at_type_ptrR_obj_repr_byte :
          forall (ty : Rtype) (p : ptr) (i sz : N),
            class_free_type ty ->     (* 0) [ty] contains no class type. Thus the object at
                                            [p] owns [sizeof(ty)] bytes at each position.
                                            A class object can be a potentially-overlapping
                                            subobject: a base or a <<[[no_unique_address]]>>
                                            member. Such an object can own fewer bytes.
                                            [sizeof] gives "the number of bytes occupied by a
                                            non-potentially-overlapping object"
                                            (<https://eel.is/c++draft/expr.sizeof#1>). The object
                                            representation is that of a /complete/ object
                                            (<https://eel.is/c++draft/basic.types.general#2>).
                                            For example, a base subobject does not contain its
                                            virtual bases. Its last bytes can be after the end
                                            of the complete object.
                                            See <<noimport/doc/cpp/sizeof.md>>. *)
            size_of σ ty = Some sz -> (* 1) [ty] has some byte-size [sz] *)
            (i < sz)%N ->             (* 2) by (1), [sz] is nonzero and [i] is a
                                            byte-offset into the object rooted at [p ,, o]

                                         NOTE: [forall ty, size_of (Tarray ty 0) = Some 0],
                                         but zero-length arrays are not permitted by the Standard
                                         (cf. <https://eel.is/c++draft/dcl.array#def:array,bound>).
                                         NOTE: if support for flexible array members is ever added,
                                         it will need to be carefully coordinated with these sorts
                                         of transport lemmas.
                                       *)
            (* 4) The existence of the "object representation" of an object of type [ty] -
               |  in conjunction with the premises - justifies "lowering" any
               |  [p |-> type_ptrR ty] fact to a collection of [(p ,, .[Tbyte ! i]) |-> type_ptrR Tbyte]
               |  facts - where [i] is a byte-offset within the [ty] ([0 <= i < sizeof(ty)]).
               v *)
            p |-> type_ptrR ty |-- (p ,, .[ Tbyte ! i ]) |-> type_ptrR Tbyte.
      End conservative.
    End type_ptrR_object_representation.

    (* [offset_congP] hoists [offset_cong] to [mpred] *)
    Definition offset_congP (σ : genv) (o1 o2 : offset) : mpred :=
      [| offset_cong σ o1 o2 |].

    (* [ptr_congP σ p1 p2] is an [mpred] which quotients [ptr_cong σ p1 p2]
       by requiring that [type_ptrR Tbyte] holds for both [p1] /and/ [p2]. This property
       is intended to be sound and sufficient for transporting certain physical
       resources between [p1] and [p2] - and we hypothesize that it is also
       necessary. The definition is after the module declarations, because it
       uses the sealed [type_ptr]; the law below states it in full.
     *)

    (* All [tptstoR Tbyte] facts can be transported over [ptr_congP] [ptr]s.

       High level meaning:
       In the C++ object model, a single byte of storage can be accessed through different pointers,
       e.g. consider [struct C { int x; int y; } c;]. The first byte of the struct can be read through
       [static_cast<byte*>(&c)] (with pointer representation [c]) as well as [static_cast<byte*>(&c.x)]
       (with pointer representation [c ,, _field "::C" "x"]). To put an ownership discipline on this
       single byte, we build an equivalence relation on pointers that allows us to transport ownership
       of the byte between these different pointers. For example, half of the ownership could live at [c]
       and the other half of the ownership can live at [c ,, _field "::C" "x"].

       The standard justifies this as follows:
       1) (cf. [tptstoR] comment) [p |-> tptstoR ty q v] ensures that [p] points to a memory
          location with C++ type [ty] and which has some value [v].
       2) (cf. [Section type_ptrR_object_representation]) [type_ptrR Tbyte] holds for all of the
          bytes (i.e. the "object reprsentation") constituting well-typed C++ objects.
       3) NOTE (JH): the following isn't quite true yet, but we'll want this when we flesh
          out [rawR]/[RAW_BYTES]:
          a) all values [v] can be converted into (potentially many) [raw_byte]s -
             which capture its "object representation"
          b) all [tptstoR ty] facts can be shattered into (potentially many)
             [tptstoR Tbyte _ (Vraw _)] facts corresponding to its "object representation"
       4) [tptstoR Tbyte _ (Vraw _)] can be transported over [ptr_congP] [ptr]s:
          a) [tptstoR Tbyte _ (Vraw _)] facts deal with the "object representation" directly
             and thus permit erasing the structure of pointers in favor of reasoning about
             relative byte offsets from a shared [ptr]-prefix.
          b) the [ptr]s are [ptr_congP] so we know that:
             i) they share a common base pointer [p_base]
             ii) the byte-offset values of the C++ offsets which reconstitute the src/dst from
                 [p_base] are equal
             iii) NOTE: (cf. [valid_ptr_nonnull_nonzero]/[type_ptr_valid_ptr]/[type_ptr_nonnull] below)
                  [p_base] has some [vaddr], but we don't currently rely on this fact.
     *)
    (* TODO: improve our axiomatic support for raw values - including "shattering"
       non-raw values into their constituent raw pieces - to enable deriving
       [_at_tptstoR_ptr_congP_transport] from [tptsto_raw_ptr_congP_transport].
     *)
    Axiom _at_tptstoR_ptr_cong_transport : forall {σ} q (p1 p2 : ptr) v,
      [| ptr_cong σ p1 p2 |] ** p1 |-> type_ptrR Tbyte ** p2 |-> type_ptrR Tbyte
      |-- p1 |-> tptstoR Tbyte q v -* p2 |-> tptstoR Tbyte q v.

    (**
     ** Deducing pointer equalities
     [same_address_eq_null] and [same_address_o_sub_eq] recover pointer
     identity in their respective null and same-array cases. General address
     equality (produced by C++ pointer comparison) does not establish object
     identity across lifetime changes.
     *)

    (** Pointer equality with [nullptr] is easy, as long as your pointer is valid.
     Validity is necessary: the C++ expression [(char * )p - (uintptr_t) p]
     produces an invalid pointer with address 0, which is not [nullptr] because
     it preserves the provenance of [p]. *)
    Axiom _at_same_address_eq_null : forall (p : ptr) tv,
      p |-> _validR tv |--
      [| same_address p nullptr <-> p = nullptr |].

    (** [p |-> type_ptrR ty] can survive the object's destruction, and [p |-> liveR]
        only states that its allocation is alive. Even together, they do not
        establish that the pointed-to object is alive. In particular, they must
        not be used to identify storage pointers with placement-new objects
        merely because their addresses and types agree. *)

  End with_cpp_logic.

    (** Padding
        [structR] and [unionR] represent the object state of an aggregate.
        Ownership of this token implies that the object is a alive. They only given when
        an object is fully constructed, and are taken back at the end of the lifetime.
        This is related to the "construction state" in Tahina's work, i.e.
        <https://inria.hal.science/file/index/docid/674663/filename/cpp-construction.pdf>
     *)
    Parameter structR : forall `{cpp_logic} {σ : genv} (cls : globname) (q : cQp.t), Rep.

  Section with_cpp_logic.
    Context `{cpp_logic} {σ}.

    #[global] Declare Instance structR_timeless : Timeless2 structR.
    #[global] Declare Instance structR_fractional : forall cls, CFractional (structR cls).
    #[global] Declare Instance structR_frac_valid : forall cls, CFracValid0 (structR cls).

    #[global] Declare Instance structR_type_ptr_observe : forall cls q,
        Observe (type_ptrR (Tnamed cls)) (structR cls q).

    (** The padding of an object is owned memory, so the allocation of the
        object is live. Like [tptstoR_live], this gives liveness only in an
        absorbing context, because [liveR] is not persistent. *)
    Axiom structR_live : forall cls q,
      structR cls q |-- liveR ** True.

  End with_cpp_logic.

  (** [unionR cls q active_member] is [q] ownership of
    the union padding for union [cls] for the active member
    [active_member]. When there is no active member the [active_member]
    is [None], otherwise it is [Some idx] where [idx] is the numeric
    index of member field.
    *)
  Parameter unionR : forall `{cpp_logic} {σ : genv} (cls : globname) (q : cQp.t) (i : option nat), Rep.

  Section with_cpp_logic.
    Context `{cpp_logic} {σ}.

    #[global] Declare Instance union_timeless :  Timeless3 unionR.
    #[global] Declare Instance union_fractional : forall cls, CFractional1 (unionR cls).
    #[global] Declare Instance union_frac_valid : forall cls, CFracValid1 (unionR cls).

    #[global] Declare Instance unionR_type_ptr_observe : forall cls q i,
        Observe (type_ptrR (Tnamed cls)) (unionR cls q i).
    #[global] Declare Instance unionR_agree : forall cls q q' i i',
        Observe2 [| i = i' |] (unionR cls q i) (unionR cls q' i').

    (** See [structR_live]. *)
    Axiom unionR_live : forall cls q i,
      unionR cls q i |-- liveR ** True.

  End with_cpp_logic.

  End with_cpp.

  (* strict validity (not past-the-end) *)
  Notation svalidR := (_validR Strict).
  (* validity (past-the-end allowed) *)
  Notation validR := (_validR Relaxed).
End CPP_LOGIC.

(* Pointer axioms. XXX Not modeled for now. *)
Module Type VALID_PTR_AXIOMS
  (Import P : PTRS_INTF)
  (Import INTF : VALUES_INTF_FUNCTOR P)
  (Import CC : CPP_LOGIC_CLASS)
  (Import RD : REP_DEFS P CC)
  (Import CPP : CPP_LOGIC P INTF CC RD).

  Implicit Types (p : ptr).

  Section with_cpp.
    Context `{cpp_logic} {σ}.

    Axiom _at_invalid_ptr_invalid : forall vt,
      invalid_ptr |-> _validR vt |-- False.

    (** Justified by [https://eel.is/c++draft/expr.add#4.1]. *)
    Axiom _at__validR_nullptr_sub_false : forall vt ty (i : Z) (_ : i <> 0),
      (nullptr ,, o_sub σ ty i) |-> _validR vt |-- False.
    (*
    TODO Controversial; if [f] is the first field, [nullptr->f] or casts relying on
    https://eel.is/c++draft/basic.compound#4 might invalidate this.
    To make this valid, we could ensure our axiomatic semantics produces
    [nullptr] instead of [nullptr ., o_field]. *)
    (* Axiom _at__validR_nullptr_field_false : forall vt f,
      (nullptr ,, o_field σ f) |-> _validR vt |-- False. *)

    (** These axioms are named after the predicate in the conclusion. *)

    (** Interpolation preserves relaxed validity at zero stride. A strict
        conclusion additionally requires a positive element size. *)
    Axiom _at__validR_sub : ∀ (i j k : Z) (p : ptr) ty vt1 vt2 vt,
      (i <= j < k)%Z ->
      (vt = Strict -> exists sz, size_of σ ty = Some sz /\ (0 < sz)%N) ->
      (p ,, o_sub σ ty i) |-> _validR vt1 |--
      (p ,, o_sub σ ty k) |-> _validR vt2 -* (p ,, o_sub σ ty j) |-> _validR vt.

    (** XXX: this axiom is convoluted but
    TODO: The intended proof of [_at_svalidR_field_sub] (and friends) is that
    (1) if [p'] normalizes to [p'' ., [ ty ! i ]], then [p' |-> validR] implies
    [p'' |-> validR].
    (2) [p ,, o_field σ f ,, o_sub σ ty i] will normalize to [p ,, o_field
    σ f ,, o_sub σ ty i], without cancellation.
    *)
    Axiom _at_svalidR_field_sub : ∀ (p : ptr) ty (i : Z) f vt,
      (0 < i)%Z ->
      (p ,, o_field σ f ,, o_sub σ ty i) |-> _validR vt |-- (p ,, o_field σ f) |-> svalidR.

    (* TODO: can we deduce that [p] is strictly valid? *)
    Axiom _at__validR_field : ∀ (p : ptr) f vt,
      (p ,, o_field σ f) |-> _validR vt |-- p |-> _validR vt.
    (* TODO: Pointers to fields can't be past-the-end, right?
    Except 0-size arrays. *)
    (* Axiom _at_svalidR_field : ∀ p f,
      (p ,, o_field σ f) |-> validR |--
      (p ,, o_field σ f) |-> svalidR. *)
    (* TODO: if we add [_at_svalidR_field], we can derive
    [_at__validR_field] from just [_at_svalidR_field] *)
    (* Axiom _at_svalidR_field : ∀ p f,
      (p ,, o_field σ f) |-> svalidR |-- p |-> svalidR. *)

    (* We're ignoring virtual inheritance here, since we have no plans to
    support it for now, but this might hold there too. *)
    Axiom _at_o_base_directly_derives : forall (p : ptr) base derived,
      (p ,, o_base σ derived base) |-> svalidR |--
      [| directly_derives σ derived base |].

    Axiom _at_o_derived_directly_derives : forall (p : ptr) base derived,
      (p ,, o_derived σ base derived) |-> svalidR |--
      [| directly_derives σ derived base |].

    (** A zero subscript after a field preserves validity, whether it is the
    identity or (for a [ty] lacking [size_of]) an invalid offset.

    This replaces the former axiom [valid_o_sub_size], concluding
    [is_Some (size_of σ ty)] from [(p ,, o_sub σ ty i) |-> _validR vt]: with
    [_at_type_ptrR_valid_plus_one], that implied [type_ptrR_size], which is unsound;
    see the comment on [_at_type_ptrR_o_field_type_ptrR]. Do not restore it. *)
    Axiom _at__validR_field_sub_0 : ∀ (p : ptr) ty f vt,
      (p ,, o_field σ f ,, o_sub σ ty 0) |-> _validR vt |-- (p ,, o_field σ f) |-> _validR vt.

    (** Inheritance alone does not constrain untrusted layout metadata. *)
    Axiom _at_type_ptrR_o_base : forall derived base (p : ptr),
      class_derives derived [base] ->
      base_layout_compatible σ derived base ->
      p |-> type_ptrR (Tnamed derived) ⊢ (p ,, _base derived base) |-> type_ptrR (Tnamed base).

    (* TODO: no condition on [fld.(mem_type)], which may lack a [size_of] (a
    flexible array member, or a class cpp2v marks unsupported). Do not restore
    [type_ptrR_size] without first guarding this axiom on
    [is_Some (size_of σ fld.(mem_type))]: together they refute [type_ptrR] at
    such a class (auto's tests/unsound/fixed_regression_tests/field_type_unsized).
    [fld] is the first field named [fld.(mem_name)], matching [offset_of]:
    when cpp2v emits several fields with one name, they all denote the first
    one's address, so [fld ∈ s_fields st] would be unsound. *)
    Axiom _at_type_ptrR_o_field_type_ptrR : forall (p : ptr) fld cls st,
      glob_def σ cls = Some (Gstruct st) ->
      snd <$> list_find (fun m => m.(mem_name) = fld.(mem_name)) st.(s_fields) = Some fld →
         p |-> type_ptrR (Tnamed cls)
      ⊢ (p ., Field cls fld.(mem_name)) |-> type_ptrR fld.(mem_type). (* TODO field names *)

    Axiom _at_type_ptrR_o_sub : forall (p : ptr) (m n : N) ty,
      (m < n)%N ->
      p |-> type_ptrR (Tarray ty n) ⊢ (p ,, _sub ty m) |-> type_ptrR ty.
  End with_cpp.
End VALID_PTR_AXIOMS.

Declare Module L : CPP_LOGIC PTRS_INTF_AXIOM VALUES_INTF_AXIOM LC REP.
Export L.

Declare Module Export VALID_PTR_REP : VALID_PTR_AXIOMS PTRS_INTF_AXIOM VALUES_INTF_AXIOM LC REP L.

(** * Sealed [mpred] wrappers of the pointer facts

[CPP_LOGIC] declares the pointer facts as [Rep]s (here [_validR]). The
[mpred] predicates below keep their old statements and names, so that clients
do not change. They are sealed with [mlock]: neither unification nor proof
search sees through them. Use [_valid_ptr.unlock] to unfold one. *)

mlock Definition _valid_ptr `{cpp_logic} (vt : validity_type) (p : ptr) : mpred :=
  p |-> _validR vt.
(* strict validity (not past-the-end) *)
Notation strict_valid_ptr := (_valid_ptr Strict).
(* validity (past-the-end allowed) *)
Notation valid_ptr := (_valid_ptr Relaxed).

mlock Definition type_ptr `{cpp_logic} {σ : genv} (c : Rtype) (p : ptr) : mpred :=
  p |-> type_ptrR c.

mlock Definition reference_to `{cpp_logic} {σ : genv} (ty : Rtype) (p : ptr) : mpred :=
  p |-> reference_toR ty.

(** ** Laws of the sealed wrappers

Each law has the name and the statement that it had when the predicate was a
parameter of [CPP_LOGIC]. It follows from the [Rep] laws of [CPP_LOGIC]. *)
Section valid_ptr_compat.
  Context `{cpp_logic} {σ}.
  Implicit Types (p : ptr).

  #[global] Instance _valid_ptr_persistent : forall b p, Persistent (_valid_ptr b p).
  Proof. rewrite _valid_ptr.unlock. apply _. Qed.
  #[global] Instance _valid_ptr_affine : forall b p, Affine (_valid_ptr b p).
  Proof. rewrite _valid_ptr.unlock. apply _. Qed.
  #[global] Instance _valid_ptr_timeless : forall b p, Timeless (_valid_ptr b p).
  Proof. rewrite _valid_ptr.unlock. apply _. Qed.

  Lemma valid_ptr_nullptr : |-- valid_ptr nullptr.
  Proof. rewrite _valid_ptr.unlock. exact _at_validR_nullptr. Qed.
  Lemma not_strictly_valid_ptr_nullptr : strict_valid_ptr nullptr |-- False.
  Proof. rewrite _valid_ptr.unlock. exact _at_svalidR_nullptr. Qed.
  Lemma strict_valid_valid : forall p,
    strict_valid_ptr p |-- valid_ptr p.
  Proof. intros. rewrite !_valid_ptr.unlock. by rewrite svalidR_validR. Qed.

  Lemma has_type_ptr' : ∀ p ty,
    has_type (Vptr p) (Tptr ty) -|-
    valid_ptr p ** [| aligned_ptr_ty ty p |].
  Proof. intros. rewrite _valid_ptr.unlock. apply _at_has_type_ptr'. Qed.

  Lemma has_type_ref' : ∀ p ty,
    has_type (Vref p) (Tref ty) |-- reference_to ty p.
  Proof. intros. rewrite reference_to.unlock. apply _at_has_type_ref'. Qed.
  Lemma has_type_rv_ref' : ∀ p ty,
    has_type (Vref p) (Trv_ref ty) |-- reference_to ty p.
  Proof. intros. rewrite reference_to.unlock. apply _at_has_type_rv_ref'. Qed.

  #[global] Instance reference_to_knowledge : Knowledge2 reference_to.
  Proof. intros ty p. rewrite reference_to.unlock. split; apply _. Qed.
  #[global] Instance reference_to_timeless : Timeless2 reference_to.
  Proof. intros ty p. rewrite reference_to.unlock. apply _. Qed.

  Lemma reference_to_erase : forall ty p,
    reference_to ty p -|- reference_to (erase_qualifiers ty) p.
  Proof. intros. rewrite !reference_to.unlock. by rewrite -reference_toR_erase. Qed.

  Lemma reference_to_intro : forall ty p,
    strict_valid_ptr p |-- has_type (Vptr p) (Tptr ty) -* reference_to ty p.
  Proof.
    intros. rewrite reference_to.unlock _valid_ptr.unlock. apply _at_reference_toR_intro.
  Qed.
  Lemma reference_to_elim : forall ty p,
    reference_to ty p |--
      [| aligned_ptr_ty ty p |] ** [| p <> nullptr |] **
      valid_ptr p ** if zero_sized_array ty then emp else strict_valid_ptr p.
  Proof.
    intros. rewrite reference_to.unlock !_valid_ptr.unlock. apply _at_reference_toR_elim.
  Qed.

  #[global] Instance _at_tptstoR_reference_to : forall {σ} p ty q v,
    Observe (reference_to ty p) (p |-> tptstoR ty q v) | 100.
  Proof. intros. rewrite reference_to.unlock. apply _at_observe, tptstoR_reference_toR. Qed.

  Lemma valid_ptr_alloc_id : forall p,
    valid_ptr p |-- [| is_Some (ptr_alloc_id p) |].
  Proof. intros. rewrite _valid_ptr.unlock. apply _at_validR_alloc_id. Qed.

  #[global] Instance _at_derivationR_strict_valid : forall this mdc q p,
    Observe (strict_valid_ptr p) (p |-> derivationR this mdc q).
  Proof. intros. rewrite _valid_ptr.unlock. apply _. Qed.

  Lemma _at_func_atR_strict_valid : forall f (p : ptr), p |-> func_atR f |-- strict_valid_ptr p.
  Proof. intros. rewrite _valid_ptr.unlock. by rewrite func_atR_svalidR. Qed.
  Lemma _at_method_atR_strict_valid : forall f (p : ptr), p |-> method_atR f |-- strict_valid_ptr p.
  Proof. intros. rewrite _valid_ptr.unlock. by rewrite method_atR_svalidR. Qed.
  Lemma _at_ctor_atR_strict_valid : forall f (p : ptr), p |-> ctor_atR f |-- strict_valid_ptr p.
  Proof. intros. rewrite _valid_ptr.unlock. by rewrite ctor_atR_svalidR. Qed.
  Lemma _at_dtor_atR_strict_valid : forall f (p : ptr), p |-> dtor_atR f |-- strict_valid_ptr p.
  Proof. intros. rewrite _valid_ptr.unlock. by rewrite dtor_atR_svalidR. Qed.

  Lemma offset_pinned_ptr_pure : forall {o z va p},
    eval_offset σ o = Some z ->
    ptr_vaddr p = Some va ->
    valid_ptr (p ,, o) |--
    [| 0 <= Z.of_N va + z |]%Z **
    [| ptr_vaddr (p ,, o) = Some (Z.to_N (Z.of_N va + z)) |].
  Proof.
    intros * He Hp. rewrite _valid_ptr.unlock.
    exact (_at_offset_pinned_ptr_pure He Hp).
  Qed.

  Lemma offset_inv_pinned_ptr_pure : forall o z va p,
    eval_offset σ o = Some z ->
    ptr_vaddr (p ,, o) = Some va ->
    valid_ptr p |--
    [| 0 <= Z.of_N va - z |]%Z **
    [| ptr_vaddr p = Some (Z.to_N (Z.of_N va - z)) |].
  Proof.
    intros * He Hp. rewrite _valid_ptr.unlock.
    exact (_at_offset_inv_pinned_ptr_pure _ _ _ _ He Hp).
  Qed.

  #[global] Instance provides_storage_valid_storage_ptr : forall storage_ptr obj_ptr ty,
    Observe (valid_ptr storage_ptr) (provides_storage storage_ptr obj_ptr ty).
  Proof. intros. rewrite _valid_ptr.unlock. apply _. Qed.
  #[global] Instance provides_storage_valid_obj_ptr : forall storage_ptr obj_ptr ty,
    Observe (valid_ptr obj_ptr) (provides_storage storage_ptr obj_ptr ty).
  Proof. intros. rewrite _valid_ptr.unlock. apply _. Qed.

  Lemma same_address_eq_null : forall p tv,
    _valid_ptr tv p |--
    [| same_address p nullptr <-> p = nullptr |].
  Proof. intros. rewrite _valid_ptr.unlock. apply _at_same_address_eq_null. Qed.

  #[global] Instance type_ptr_persistent : forall p ty,
    Persistent (type_ptr ty p).
  Proof. rewrite type_ptr.unlock. apply _. Qed.
  #[global] Instance type_ptr_affine : forall p ty,
    Affine (type_ptr ty p).
  Proof. rewrite type_ptr.unlock. apply _. Qed.
  #[global] Instance type_ptr_timeless : forall p ty,
    Timeless (type_ptr ty p).
  Proof. rewrite type_ptr.unlock. apply _. Qed.

  Lemma type_ptr_erase : forall ty p,
    type_ptr ty p -|- type_ptr (erase_qualifiers ty) p.
  Proof. intros. rewrite !type_ptr.unlock. by rewrite -type_ptrR_erase. Qed.

  Lemma type_ptr_aligned_pure : forall ty p,
    type_ptr ty p |-- [| aligned_ptr_ty ty p |].
  Proof. intros. rewrite type_ptr.unlock. apply _at_type_ptrR_aligned_pure. Qed.

  Lemma type_ptr_realigned : forall n ty p,
    [| aligned_ptr_ty ty p |] ** type_ptr (Trealigned n ty) p -|-
    [| aligned_ptr_ty (Trealigned n ty) p |] ** type_ptr ty p.
  Proof. intros. rewrite !type_ptr.unlock. apply _at_type_ptrR_realigned. Qed.

  Lemma type_ptr_off_nonnull : forall ty p o,
    type_ptr ty (p ,, o) |-- [| p <> nullptr |].
  Proof. intros. rewrite type_ptr.unlock. apply _at_type_ptrR_off_nonnull. Qed.

  Lemma _at_tptstoR_type_ptr : forall ty q p v,
    Observe (type_ptr ty p) (p |-> tptstoR ty q v).
  Proof. intros. rewrite type_ptr.unlock. apply _at_observe, tptstoR_type_ptrR. Qed.

  Lemma type_ptr_strict_valid : forall ty p,
    type_ptr ty p |-- strict_valid_ptr p.
  Proof.
    intros. rewrite type_ptr.unlock _valid_ptr.unlock. by rewrite type_ptrR_svalidR.
  Qed.
  Lemma type_ptr_valid_plus_one : forall ty p,
    type_ptr ty p |-- valid_ptr (p ,, o_sub σ ty 1).
  Proof.
    intros. rewrite type_ptr.unlock _valid_ptr.unlock. apply _at_type_ptrR_valid_plus_one.
  Qed.

  Lemma type_ptr_obj_repr_byte :
    forall (ty : Rtype) (p : ptr) (i sz : N),
      class_free_type ty ->
      size_of σ ty = Some sz ->
      (i < sz)%N ->
      type_ptr ty p |-- type_ptr Tbyte (p ,, .[ Tbyte ! i ]).
  Proof.
    intros * Hty Hsz Hi. rewrite !type_ptr.unlock.
    exact (_at_type_ptrR_obj_repr_byte ty p i sz Hty Hsz Hi).
  Qed.

  (* NOTE: This might be reasonable to axiomatize directly; cf. the [NOTE] above
     [Section conservative] in [VALID_PTR_AXIOMS]. *)
  Lemma type_ptr_obj_repr :
    forall (ty : Rtype) (p : ptr) (sz : N),
      class_free_type ty ->
      size_of σ ty = Some sz ->
      type_ptr ty p |-- [∗list] i ∈ seqN 0 sz, type_ptr Tbyte (p .[ Tbyte ! Z.of_N i ]).
  Proof.
    intros * Hty Hsz; iIntros "#tptr".
    iApply big_sepL_intro; iIntros "!>" (k n) "%Hn'".
    assert (lookup (K:=N) (N.of_nat k) (seqN 0%N sz) = Some n)
      as Hn
      by (unfold lookupN, list_lookupN; rewrite Nat2N.id //);
      clear Hn'.
    apply lookupN_seqN in Hn as [? ?].
    iDestruct (type_ptr_obj_repr_byte ty p n sz Hty Hsz ltac:(lia) with "tptr") as "$".
  Qed.

  #[global] Instance _at_structR_type_ptr_observe : forall p cls q,
      Observe (type_ptr (Tnamed cls) p) (p |-> structR cls q).
  Proof. intros. rewrite type_ptr.unlock. apply _. Qed.
  #[global] Instance _at_unionR_type_ptr_observe : forall p cls q i,
      Observe (type_ptr (Tnamed cls) p) (p |-> unionR cls q i).
  Proof. intros. rewrite type_ptr.unlock. apply _. Qed.

  (* [ptr_congP σ p1 p2] is an [mpred] which quotients [ptr_cong σ p1 p2]
     by requiring that [type_ptr Tbyte] holds for both [p1] /and/ [p2]. This property
     is intended to be sound and sufficient for transporting certain physical
     resources between [p1] and [p2] - and we hypothesize that it is also
     necessary.
   *)
  Definition ptr_congP (σ : genv) (p1 p2 : ptr) : mpred :=
    [| ptr_cong σ p1 p2 |] ** type_ptr Tbyte p1 ** type_ptr Tbyte p2.

  Lemma _at_tptstoR_ptr_congP_transport : forall {σ} q p1 p2 v,
    ptr_congP σ p1 p2 |-- p1 |-> tptstoR Tbyte q v -* p2 |-> tptstoR Tbyte q v.
  Proof.
    intros. rewrite /ptr_congP !type_ptr.unlock. apply _at_tptstoR_ptr_cong_transport.
  Qed.
End valid_ptr_compat.

(** Laws of [VALID_PTR_AXIOMS], under the module name that they had when
they were axioms. *)
Module Export VALID_PTR.
  Section valid_ptr_compat.
  Context `{cpp_logic} {σ}.
  Implicit Types (p : ptr).

  Lemma invalid_ptr_invalid : forall vt,
    _valid_ptr vt invalid_ptr |-- False.
  Proof. intros. rewrite _valid_ptr.unlock. apply _at_invalid_ptr_invalid. Qed.

  Lemma _valid_ptr_nullptr_sub_false : forall vt ty (i : Z) (_ : i <> 0),
    _valid_ptr vt (nullptr ,, o_sub σ ty i) |-- False.
  Proof. intros. rewrite _valid_ptr.unlock. by apply _at__validR_nullptr_sub_false. Qed.

  Lemma _valid_ptr_sub : ∀ (i j k : Z) p ty vt1 vt2 vt,
    (i <= j < k)%Z ->
    (vt = Strict -> exists sz, size_of σ ty = Some sz /\ (0 < sz)%N) ->
    _valid_ptr vt1 (p ,, o_sub σ ty i) |--
    _valid_ptr vt2 (p ,, o_sub σ ty k) -* _valid_ptr vt (p ,, o_sub σ ty j).
  Proof. intros. rewrite !_valid_ptr.unlock. by apply _at__validR_sub. Qed.

  Lemma strict_valid_ptr_sub : ∀ (i j k : Z) p ty vt1 vt2,
    (i <= j < k)%Z ->
    (exists sz, size_of σ ty = Some sz /\ (0 < sz)%N) ->
    _valid_ptr vt1 (p ,, o_sub σ ty i) |--
    _valid_ptr vt2 (p ,, o_sub σ ty k) -* strict_valid_ptr (p ,, o_sub σ ty j).
  Proof.
    intros i j k p ty vt1 vt2 Hijk Hsize.
    apply (_valid_ptr_sub i j k p ty vt1 vt2 Strict Hijk).
    intros _. exact Hsize.
  Qed.

  Lemma strict_valid_ptr_field_sub : ∀ (p : ptr) ty (i : Z) f vt,
    (0 < i)%Z ->
    _valid_ptr vt (p ,, o_field σ f ,, o_sub σ ty i) |-- strict_valid_ptr (p ,, o_field σ f).
  Proof. intros. rewrite !_valid_ptr.unlock. by apply _at_svalidR_field_sub. Qed.

  Lemma _valid_ptr_field : ∀ p f vt,
    _valid_ptr vt (p ,, o_field σ f) |-- _valid_ptr vt p.
  Proof. intros. rewrite !_valid_ptr.unlock. apply _at__validR_field. Qed.

  Lemma o_base_directly_derives : forall p base derived,
    strict_valid_ptr (p ,, o_base σ derived base) |--
    [| directly_derives σ derived base |].
  Proof. intros. rewrite _valid_ptr.unlock. apply _at_o_base_directly_derives. Qed.

  Lemma o_derived_directly_derives : forall p base derived,
    strict_valid_ptr (p ,, o_derived σ base derived) |--
    [| directly_derives σ derived base |].
  Proof. intros. rewrite _valid_ptr.unlock. apply _at_o_derived_directly_derives. Qed.

  Lemma _valid_ptr_field_sub_0 : ∀ (p : ptr) ty f vt,
    _valid_ptr vt (p ,, o_field σ f ,, o_sub σ ty 0) |-- _valid_ptr vt (p ,, o_field σ f).
  Proof. intros. rewrite !_valid_ptr.unlock. apply _at__validR_field_sub_0. Qed.

  Lemma type_ptr_o_base : forall derived base p,
    class_derives derived [base] ->
    base_layout_compatible σ derived base ->
    type_ptr (Tnamed derived) p ⊢ type_ptr (Tnamed base) (p ,, _base derived base).
  Proof.
    intros * H1 H2. rewrite !type_ptr.unlock.
    exact (_at_type_ptrR_o_base derived base p H1 H2).
  Qed.

  Lemma type_ptr_o_field_type_ptr : forall p fld cls st,
    glob_def σ cls = Some (Gstruct st) ->
    snd <$> list_find (fun m => m.(mem_name) = fld.(mem_name)) st.(s_fields) = Some fld →
       type_ptr (Tnamed cls) p
    ⊢ type_ptr fld.(mem_type) (p ., Field cls fld.(mem_name)). (* TODO field names *)
  Proof.
    intros * H1 H2. rewrite !type_ptr.unlock.
    exact (_at_type_ptrR_o_field_type_ptrR p fld cls st H1 H2).
  Qed.

  Lemma type_ptr_o_sub : forall p (m n : N) ty,
    (m < n)%N ->
    type_ptr (Tarray ty n) p ⊢ type_ptr ty (p ,, _sub ty m).
  Proof. intros. rewrite !type_ptr.unlock. by apply _at_type_ptrR_o_sub. Qed.
  End valid_ptr_compat.
End VALID_PTR.

Section valid_ptr_code.
  Context `{cpp_logic} {σ}.

  Lemma _at_func_atR_valid : forall f (p : ptr), p |-> func_atR f |-- valid_ptr p.
  Proof. intros. rewrite _at_func_atR_strict_valid; apply strict_valid_valid. Qed.
  Lemma _at_method_atR_valid : forall f (p : ptr), p |-> method_atR f |-- valid_ptr p.
  Proof. intros. rewrite _at_method_atR_strict_valid; apply strict_valid_valid. Qed.
  Lemma _at_ctor_atR_valid : forall f (p : ptr), p |-> ctor_atR f |-- valid_ptr p.
  Proof. intros. rewrite _at_ctor_atR_strict_valid; apply strict_valid_valid. Qed.
  Lemma _at_dtor_atR_valid : forall f (p : ptr), p |-> dtor_atR f |-- valid_ptr p.
  Proof. intros. rewrite _at_dtor_atR_strict_valid; apply strict_valid_valid. Qed.
End valid_ptr_code.

mlock Definition exposed_ptr `{cpp_logic} p : mpred :=
  valid_ptr p ** ∃ aid, [| ptr_alloc_id p = Some aid |] ** exposed_aid aid.

(** Physical representation of pointers. *)
(** [pinned_ptr va p] states that the abstract pointer [p] is tied to a
  virtual address [va].
  [pinned_ptr] will only hold on pointers that are associated to addresses,
  but other pointers exist. *)
mlock Definition pinned_ptr `{cpp_logic} {σ} (va : vaddr) (p : ptr) : mpred :=
  [| ptr_vaddr p = Some va |] ** exposed_ptr p.

Notation pinned_ptr_Z va p :=
  ([| 0 <= va |]%Z ** pinned_ptr (Z.to_N va) p).

Section pinned_ptr_def.
  Context `{cpp_logic} {σ}.

  #[global] Instance exposed_ptr_persistent p : Persistent (exposed_ptr p).
  Proof. rewrite exposed_ptr.unlock. apply _. Qed.
  #[global] Instance exposed_ptr_affine p : Affine (exposed_ptr p).
  Proof. rewrite exposed_ptr.unlock. apply _. Qed.
  #[global] Instance exposed_ptr_timeless p : Timeless (exposed_ptr p).
  Proof. rewrite exposed_ptr.unlock. apply _. Qed.
  #[global] Instance exposed_ptr_valid p :
    Observe (valid_ptr p) (exposed_ptr p).
  Proof. rewrite exposed_ptr.unlock. apply _. Qed.

  Lemma exposed_ptr_nullptr : |-- exposed_ptr nullptr.
  Proof.
    rewrite exposed_ptr.unlock ptr_alloc_id_nullptr.
    iDestruct valid_ptr_nullptr as "$". iExists _.
    by iDestruct exposed_aid_null_alloc_id as "$".
  Qed.

  Lemma offset2_exposed_ptr p o1 o2 :
    valid_ptr (p ,, o2) |-- exposed_ptr (p ,, o1) -* exposed_ptr (p ,, o2).
  Proof.
    rewrite exposed_ptr.unlock.
    iIntros "#V2 #[V1 E]"; iFrame "V2".
    iDestruct (valid_ptr_alloc_id with "V1") as %?.
    iDestruct (valid_ptr_alloc_id with "V2") as %?.
    by rewrite ptr_alloc_id_offset // ptr_alloc_id_offset.
  Qed.

  Lemma offset_exposed_ptr p o :
    valid_ptr (p ,, o) |-- exposed_ptr p -* exposed_ptr (p ,, o).
  Proof. rewrite -{2}(offset_ptr_id p). apply offset2_exposed_ptr. Qed.

  Lemma offset_inv_exposed_ptr p o :
    valid_ptr p |-- exposed_ptr (p ,, o) -* exposed_ptr p.
  Proof. rewrite -{1 3}(offset_ptr_id p). apply offset2_exposed_ptr. Qed.

  Lemma offset_exposed_ptr_all p o :
    valid_ptr p ∗ valid_ptr (p ,, o) ⊢ exposed_ptr p ∗-∗ exposed_ptr (p ,, o).
  Proof.
    iIntros "#[V V']"; iSplit.
    by iApply offset_exposed_ptr.
    by iApply offset_inv_exposed_ptr.
  Qed.

  #[global] Instance pinned_ptr_persistent va p : Persistent (pinned_ptr va p).
  Proof. rewrite pinned_ptr.unlock. apply _. Qed.
  #[global] Instance pinned_ptr_affine va p : Affine (pinned_ptr va p).
  Proof. rewrite pinned_ptr.unlock. apply _. Qed.
  #[global] Instance pinned_ptr_timeless va p : Timeless (pinned_ptr va p).
  Proof. rewrite pinned_ptr.unlock. apply _. Qed.

  Lemma pinned_ptr_intro p va :
    ptr_vaddr p = Some va -> exposed_ptr p |-- pinned_ptr va p.
  Proof. rewrite pinned_ptr.unlock. by iIntros (?) "$". Qed.

  #[global] Instance pinned_ptr_ptr_vaddr va p :
    Observe [| ptr_vaddr p = Some va |] (pinned_ptr va p).
  Proof. rewrite pinned_ptr.unlock. apply _. Qed.

  Lemma pinned_ptr_change_va_eq (p : ptr) (va va' : vaddr)
    (Heq : ptr_vaddr p = Some va) :
    pinned_ptr va' p |--  [| va' = va |] ** pinned_ptr va p.
  Proof.
    iIntros "#P".
    iDestruct (observe_elim_pure (ptr_vaddr p = Some va') with "P") as %?.
    simplify_eq. auto.
  Qed.

  Lemma pinned_ptr_change_va p va va'
    (Heq : ptr_vaddr p = Some va) :
    pinned_ptr va' p |-- pinned_ptr va p.
  Proof. rewrite pinned_ptr_change_va_eq //. by iIntros "[_ $]". Qed.

  #[global] Instance pinned_ptr_agree va1 va2 p :
    Observe2 [| va1 = va2 |] (pinned_ptr va1 p) (pinned_ptr va2 p).
  Proof.
    iIntros "#P1 #P2 !>".
    iDestruct (observe_elim_pure (_ = _) with "P1") as %?.
    iDestruct (observe_elim_pure (_ = _) with "P2") as %?; simplify_eq.
    by [].
  Qed.

  #[global] Instance pinned_ptr_valid va p :
    Observe (valid_ptr p) (pinned_ptr va p).
  Proof. rewrite pinned_ptr.unlock. apply _. Qed.

  (** Just a corollary of [provides_storage_same_address] in the style of
  [provides_storage_pinned_ptr]. *)
  Lemma provides_storage_pinned_ptr_pure {storage_ptr obj_ptr aty va} :
    ptr_vaddr storage_ptr = Some va ->
    provides_storage storage_ptr obj_ptr aty |-- [| ptr_vaddr obj_ptr = Some va |].
  Proof. rewrite provides_storage_same_address. by iIntros (HP <-). Qed.
End pinned_ptr_def.

Section with_cpp.
  Context `{cpp_logic} {σ}.

  Lemma same_address_bool_null p tv :
    _valid_ptr tv p |--
    [| same_address_bool p nullptr = bool_decide (p = nullptr) |].
  Proof. rewrite same_address_eq_null; iIntros "!%". apply bool_decide_ext. Qed.

  Lemma valid_ptr_zero_null p :
    ptr_vaddr p = Some 0%N ->
    valid_ptr p |-- [| p = nullptr |].
  Proof.
    rewrite same_address_eq_null.
    iIntros (Haddr [Hsuff _]) "!%". apply: Hsuff.
    rewrite same_address_iff ptr_vaddr_nullptr; naive_solver.
  Qed.

  Lemma valid_ptr_nonnull_nonzero p :
    p <> nullptr ->
    valid_ptr p |-- [| ptr_vaddr p <> Some 0%N |].
  Proof.
    destruct (decide (ptr_vaddr p = Some 0%N)); last naive_solver.
    rewrite valid_ptr_zero_null; naive_solver.
  Qed.

  Lemma type_ptr_nonnull ty p :
    type_ptr ty p |-- [| p <> nullptr |].
  Proof. rewrite -{1}(offset_ptr_id p). apply type_ptr_off_nonnull. Qed.

  #[global] Instance type_ptr_observe_nonnull ty p :
    Observe [| p <> nullptr |] (type_ptr ty p).
  Proof. rewrite type_ptr_nonnull. refine _. Qed.

  #[global] Instance pinned_ptr_unique va va' p :
    Observe2 [| va = va' |] (pinned_ptr va p) (pinned_ptr va' p).
  Proof.
    rewrite pinned_ptr.unlock.
    iIntros "[%H1 _] [%H2 _] !> !%". congruence.
  Qed.

  Lemma offset_2_pinned_ptr_pure o1 o2 z1 z2 va p :
    eval_offset σ o1 = Some z1 ->
    eval_offset σ o2 = Some z2 ->
    ptr_vaddr (p ,, o1) = Some va ->
    valid_ptr p |-- valid_ptr (p ,, o1) -* valid_ptr (p ,, o2) -*
    [| 0 <= Z.of_N va - z1 + z2 |]%Z **
    [| ptr_vaddr (p ,, o2) = Some (Z.to_N (Z.of_N va - z1 + z2)) |].
  Proof.
    iIntros (He1 He2 Hpin1) "V V1 V2".
    iDestruct (offset_inv_pinned_ptr_pure o1 z1 va p He1 Hpin1 with "V") as %[Hle1 Hp].
    iDestruct (offset_pinned_ptr_pure with "V2") as %[Hle2 Hgoal]; [done..|].
    iIntros "!%". by rewrite Z2N.id in Hgoal, Hle2.
  Qed.

  Lemma pinned_ptr_null : |-- pinned_ptr 0 nullptr.
  Proof.
    rewrite pinned_ptr.unlock.
    iFrame (ptr_vaddr_nullptr).
    iApply exposed_ptr_nullptr.
  Qed.

  #[global] Instance pinned_ptr_zero_is_null (p : ptr) :
    Observe [| p = nullptr |] (pinned_ptr 0 p).
  Proof.
    rewrite pinned_ptr.unlock.
    iIntros "[%Heq #E]".
    rewrite -valid_ptr_zero_null //.
    by iApply (exposed_ptr_valid with "E").
  Qed.

  #[global] Instance pinned_ptr_null_is_zero addr :
    Observe [| addr = 0 |]%N (pinned_ptr addr nullptr).
  Proof.
    rewrite pinned_ptr.unlock ptr_vaddr_nullptr.
    apply: (observe_derive_only_provable (Some 0%N = Some addr)); naive_solver.
  Qed.

  Lemma pinned_ptr_same_address pp1 pp2 v :
    same_address pp1 pp2 ->
    exposed_ptr pp2 |-- pinned_ptr v pp1 -* pinned_ptr v pp2.
  Proof.
    rewrite pinned_ptr.unlock.
    by iIntros ((? & -> & ->)%same_address_iff) "$ [%Hp _] !%".
  Qed.

  Lemma offset_pinned_ptr_Z o z va p :
    eval_offset _ o = Some z ->
    valid_ptr (p ,, o) |--
    pinned_ptr va p -*
    pinned_ptr_Z (Z.of_N va + z) (p ,, o).
  Proof.
    rewrite pinned_ptr.unlock.
    iIntros (He) "#V' #(%P & E)".
    iDestruct (offset_pinned_ptr_pure with "V'") as "[$ $]"; [done..|].
    by iApply offset_exposed_ptr.
  Qed.

  Lemma offset_pinned_ptr o z va p :
    eval_offset _ o = Some z ->
    valid_ptr (p ,, o) |--
    pinned_ptr va p -*
    pinned_ptr (Z.to_N (Z.of_N va + z)) (p ,, o).
  Proof.
    iIntros (?) "V P".
    by iDestruct (offset_pinned_ptr_Z with "V P") as "[_ $]".
  Qed.

  Lemma offset_inv_pinned_ptr_Z o z va p :
    eval_offset _ o = Some z ->
    valid_ptr p |--
    pinned_ptr va (p ,, o) -*
    pinned_ptr_Z (Z.of_N va - z) p.
  Proof.
    rewrite pinned_ptr.unlock.
    iIntros (He) "#V #(%P & E)".
    iDestruct (offset_inv_pinned_ptr_pure o z va p He P with "V") as "-#[$$]".
    by iApply offset_inv_exposed_ptr.
  Qed.

  Lemma offset_2_pinned_ptr_Z o1 o2 z1 z2 va p :
    eval_offset σ o1 = Some z1 ->
    eval_offset σ o2 = Some z2 ->
    valid_ptr p |-- valid_ptr (p ,, o1) -* valid_ptr (p ,, o2) -*
    pinned_ptr va (p ,, o1) -*
    pinned_ptr_Z (Z.of_N va - z1 + z2) (p ,, o2).
  Proof.
    rewrite pinned_ptr.unlock.
    iIntros (He1 He2) "V V1 #V2 #(%P & E)".
    iDestruct (offset_2_pinned_ptr_pure with "V V1 V2") as "[$$]"; [done..|].
    by iApply offset2_exposed_ptr.
  Qed.

  Lemma pinned_ptr_aligned_divide va n p :
    pinned_ptr va p ⊢
    [| aligned_ptr n p <-> (n | va)%N |].
  Proof.
    rewrite pinned_ptr.unlock; iIntros "(%P & _) !%".
    exact: pinned_ptr_pure_aligned_divide.
  Qed.

  Lemma pinned_ptr_pure_type_divide_1 va n p ty
    (Hal : align_of ty = Some n) :
    type_ptr ty p ⊢ [| ptr_vaddr p = Some va |] -∗ [| (n | va)%N |].
  Proof.
    rewrite type_ptr_aligned_pure. iIntros "!%".
    exact: pinned_ptr_pure_divide_1.
  Qed.

  Lemma pinned_ptr_type_divide_1 va n p ty
    (Hal : align_of ty = Some n) :
    type_ptr ty p ⊢ pinned_ptr va p -∗ [| (n | va)%N |].
  Proof.
    rewrite pinned_ptr.unlock.
    iIntros "#? #(? & _)". by iApply pinned_ptr_pure_type_divide_1.
  Qed.

  Lemma shift_pinned_ptr_Z_sub ty z va (p1 p2 : ptr) o:
    p1 ,, o_sub _ ty z = p2 ->
    size_of σ ty = Some o ->
        valid_ptr p2 ** pinned_ptr va p1
    |-- pinned_ptr_Z (Z.of_N va + z * Z.of_N o) p2.
  Proof.
    move => <- Eo.
    iIntros "[val pin1]".
    iApply (offset_pinned_ptr_Z with "val") => //.
    by rewrite eval_o_sub Eo //= Z.mul_comm.
  Qed.

  Lemma shift_pinned_ptr_sub ty z va (p1 p2 : ptr) o:
    p1 ,, o_sub _ ty z = p2 ->
    size_of σ ty = Some o ->
        valid_ptr p2 ** pinned_ptr va p1
    |-- pinned_ptr (Z.to_N (Z.of_N va + z * Z.of_N o)) p2.
  Proof.
    iIntros (??) "VP".
    by iDestruct (shift_pinned_ptr_Z_sub with "VP") as "[_ $]".
  Qed.

  Lemma _valid_valid p vt : _valid_ptr vt p |-- valid_ptr p.
  Proof. case: vt => [|//]. exact: strict_valid_valid. Qed.

  Lemma valid_ptr_sub (i j k : Z) p ty vt
    (Hj : (i <= j <= k)%Z) :
    _valid_ptr vt (p ,, o_sub σ ty i) |--
    _valid_ptr vt (p ,, o_sub σ ty k) -* valid_ptr (p ,, o_sub σ ty j).
  Proof.
    destruct (decide (j = k)) as [->|Hne].
    { rewrite -_valid_valid. by iIntros "_ $". }
    apply (_valid_ptr_sub i j k p ty vt vt Relaxed); [lia|discriminate].
  Qed.

  Lemma _valid_ptr_field_sub (i : Z) (p : ptr) ty f vt (Hle : (0 <= i)%Z) :
    _valid_ptr vt (p ,, o_field σ f ,, o_sub σ ty i) |-- _valid_ptr vt (p ,, o_field σ f).
  Proof.
    iIntros "V". case: (decide (i = 0)%Z) Hle => [-> _|Hne Hle].
    - by rewrite _valid_ptr_field_sub_0.
    - rewrite strict_valid_ptr_field_sub; last by lia.
      case: vt => //. by rewrite strict_valid_valid.
  Qed.

  Lemma o_base_derived_strict p base derived :
    strict_valid_ptr (p ,, o_base σ derived base) |--
    [| p ,, o_base σ derived base ,, o_derived σ base derived = p |].
  Proof.
    rewrite o_base_directly_derives. f_equiv => ?. exact: o_base_derived.
  Qed.

  Lemma o_derived_base_strict p base derived :
    strict_valid_ptr (p ,, o_derived σ base derived) |--
    [| p ,, o_derived σ base derived ,, o_base σ derived base = p |].
  Proof.
    rewrite o_derived_directly_derives. f_equiv => ?. exact: o_derived_base.
  Qed.

  Lemma o_derived_base_type p base derived ty :
    type_ptr ty (p ,, o_derived σ base derived) |--
    [| p ,, o_derived σ base derived ,, o_base σ derived base = p |].
  Proof. rewrite type_ptr_strict_valid. apply (o_derived_base_strict p). Qed.

  (** [_inv] because unlike [type_ptr_o_base] and [type_ptr_o_field_type_ptr],
  this lemma fits the [type_ptr _ (p ,, o) ⊢ type_ptr _ p] schema instead of the
  converse. *)
  Lemma type_ptr_o_derived_inv derived base p :
    class_derives derived [base] ->
    base_layout_compatible σ derived base ->
    type_ptr (Tnamed derived) (p ,, _derived base derived) |--
    type_ptr (Tnamed base) p.
  Proof.
    iIntros (Hcd Hlayout) "T".
    iDestruct (o_derived_base_type with "T") as %Hp.
    by rewrite (type_ptr_o_base _ _ _ Hcd Hlayout) Hp.
  Qed.

  (** [p] is a valid pointer value in the sense of the standard, or
  "standard-valid" (https://eel.is/c++draft/basic.compound#3.1), that is both
  valid (in our sense) and live.

  In particular, [p] is a valid pointer value even when accounting for
  pointer zapping.
  *)
  Definition _valid_live_ptr vt (p : ptr) : mpred :=
    _valid_ptr vt p ∗ p |-> liveR.
  Definition valid_live_ptr p : mpred := _valid_live_ptr Relaxed p.
  Definition strict_valid_live_ptr p : mpred := _valid_live_ptr Strict p.

  (** Equal offsets keep equal addresses. *)
  Lemma same_address_offset p1 p2 o z :
    same_address p1 p2 -> eval_offset σ o = Some z ->
    valid_ptr (p1 ,, o) ** valid_ptr (p2 ,, o) |--
    [| same_address (p1 ,, o) (p2 ,, o) |].
  Proof.
    intros (va & Hva1 & Hva2)%same_address_iff Ho. iIntros "[V1 V2]".
    iDestruct (offset_pinned_ptr_pure Ho Hva1 with "V1") as %[_ H1].
    iDestruct (offset_pinned_ptr_pure Ho Hva2 with "V2") as %[_ H2].
    iPureIntro. exact: same_address_intro.
  Qed.

  Lemma offset_ptr_congP (p : ptr) o1 o2 :
    offset_congP σ o1 o2 |--
    type_ptr Tbyte (p ,, o1) -*
    type_ptr Tbyte (p ,, o2) -*
    ptr_congP σ (p ,, o1) (p ,, o2).
  Proof.
    iIntros "% T1 T2". rewrite /ptr_congP. iFrame "T1 T2".
    auto using offset_ptr_cong.
  Qed.

  (** *** Just wrappers. *)
  (** We can lift validity entailments through [Observe] (using
  [Observe_mono]. These are not instances, to avoid causing slowdowns in
  proof search. *)
  Lemma observe_strict_valid_valid
    `(Hobs : !Observe (strict_valid_ptr p) P) : Observe (valid_ptr p) P.
  Proof. by rewrite -strict_valid_valid. Qed.

  Lemma observe_type_ptr_strict_valid
    `(Hobs : !Observe (type_ptr ty p) P) : Observe (strict_valid_ptr p) P.
  Proof. by rewrite -type_ptr_strict_valid. Qed.

  Lemma observe_type_ptr_valid_plus_one
    `(Hobs : !Observe (type_ptr ty p) P) : Observe (valid_ptr (p ,, o_sub σ ty 1)) P.
  Proof. by rewrite -type_ptr_valid_plus_one. Qed.

  Lemma type_ptr_valid ty p : type_ptr ty p |-- valid_ptr p.
  Proof. by rewrite type_ptr_strict_valid strict_valid_valid. Qed.

  Lemma type_ptr__valid ty p vt : type_ptr ty p |-- _valid_ptr vt p.
  Proof.
    case: vt.
    apply type_ptr_strict_valid.
    apply type_ptr_valid.
  Qed.

  (*
  #[global] Instance type_ptr_size_observe ty p :
    Observe [| is_Some (size_of σ ty) |] (type_ptr ty p).
  Proof. rewrite type_ptr_size. apply _. Qed.
  *)

  #[global] Instance valid_ptr_sub_0 (p : ptr) ty :
    HasSize ty ->
    Observe (valid_ptr (p ,, o_sub σ ty 0)) (valid_ptr p).
  Proof. intros. rewrite offset_ptr_sub_0 //. refine _. Qed.
  #[global] Instance type_ptr_sub_0 (p : ptr) ty :
    HasSize ty ->
    Observe (valid_ptr (p ,, o_sub σ ty 0)) (type_ptr ty p).
  Proof.
    intros. by rewrite type_ptr_valid; apply valid_ptr_sub_0.
  Qed.
  #[global] Instance type_ptr_valid_ptr_next (p : ptr) ty (m n : Z) :
    (m = n + 1)%Z ->
    Observe (valid_ptr (p ,, o_sub σ ty m)) (type_ptr ty (p ,, o_sub σ ty n)).
  Proof.
    intros; subst.
    iIntros "X".
    iDestruct (observe (valid_ptr (p ,, o_sub _ _ _ ,, o_sub _ _ _)) with "X") as "z".
    apply observe_type_ptr_valid_plus_one. refine _.
    by rewrite o_sub_sub.
  Qed.

  Lemma same_alloc_refl p : valid_ptr p ⊢ [| same_alloc p p |].
  Proof.
    rewrite valid_ptr_alloc_id same_alloc_iff. iIntros "!%". case; naive_solver.
  Qed.

  (** Unfolding of [liveR]. *)
  Lemma _at_liveR (p : ptr) :
    p |-> liveR ⊣⊢ default False%I (live_alloc_id <$> ptr_alloc_id p).
  Proof. by rewrite /liveR _at_as_Rep. Qed.

  Lemma _at_liveR_has_alloc_id (p : ptr) :
    p |-> liveR ⊢ ∃ aid, [| ptr_alloc_id p = Some aid |] ∗ live_alloc_id aid.
  Proof.
    rewrite _at_liveR. iIntros.
    case: (ptr_alloc_id p) => /= [aid|]; eauto.
  Qed.

End with_cpp.

Section has_type.
  Context `{cpp_logic} {σ}.

  (** [has_type] *)

  #[global] Instance has_type_knowledge : Knowledge2 has_type_or_undef.
  Proof. rewrite has_type_or_undef_unfold; split; apply _. Qed.
  #[global] Instance has_type_timeless : Timeless2 has_type_or_undef.
  Proof. rewrite has_type_or_undef_unfold; apply _. Qed.

  Lemma has_type_nonptr v ty :
    nonptr_prim_type ty ->
    has_type v ty -|- [| has_type_prop v ty |].
  Proof.
    intros. split'.
    - by rewrite -has_type_has_type_prop.
    - by rewrite -has_type_prop_has_type_noptr.
  Qed.

  Lemma has_type_qual_iff t q x :
    has_type x t -|- has_type x (Tqualified q t).
  Proof.
    by rewrite (has_type_erase_qualifiers t)
      (has_type_erase_qualifiers (Tqualified _ _)).
  Qed.

  Lemma has_type_drop_qualifiers v ty :
    has_type v ty -|- has_type v (drop_qualifiers ty).
  Proof.
    rewrite (has_type_erase_qualifiers (drop_qualifiers _)) erase_drop_qualifiers.
    by rewrite -has_type_erase_qualifiers.
  Qed.

  Lemma has_type_unrealign_head v ty :
    has_type v (unrealign_head ty) -|- has_type v ty.
  Proof.
    induction ty => //=.
    - by rewrite -!has_type_qual_iff.
    - by rewrite has_type_realigned.
  Qed.

  Lemma has_type_val_related ty v1 v2 :
    val_related ty v1 v2 ->
    has_type v1 ty -|- has_type v2 ty.
  Proof.
    induction 1.
    { done. }
    { by rewrite -!has_type_qual_iff. }
    { by rewrite !has_type_realigned. }
    all: by rewrite !has_type_nonptr ?has_type_prop_raw_bytes_of_val.
  Qed.

  (** [has_type_or_undef] *)

  Definition is_undef (v : val) : bool :=
    if v is Vundef then true else false.

  Lemma has_type_or_undef_undef t : |-- has_type_or_undef Vundef t.
  Proof. rewrite has_type_or_undef_unfold. by iRight. Qed.

  Lemma has_type_or_undef_nonundef t v :
    ~~ is_undef v -> has_type_or_undef v t -|- has_type v t.
  Proof.
    intros. rewrite has_type_or_undef_unfold. split'.
    - iIntros "[$ | %]". by destruct v.
    - iIntros "?". by iLeft.
  Qed.

  Lemma has_type_or_undef_qual_iff t q v :
    has_type_or_undef v t -|- has_type_or_undef v (Tqualified q t).
  Proof.
    by rewrite !has_type_or_undef_unfold -!has_type_qual_iff.
  Qed.

  Lemma has_type_or_undef_realigned n t v :
    has_type_or_undef v (Trealigned n t) -|- has_type_or_undef v t.
  Proof. by rewrite !has_type_or_undef_unfold has_type_realigned. Qed.

  Lemma has_type_or_undef_val_related ty v1 v2 :
    val_related ty v1 v2 ->
    has_type_or_undef v1 ty |-- has_type_or_undef v2 ty.
  Proof.
    induction 1.
    { done. }
    { by rewrite -!has_type_or_undef_qual_iff. }
    { by rewrite !has_type_or_undef_realigned. }
    all: rewrite !has_type_or_undef_nonundef//.
    all: by rewrite !has_type_nonptr// has_type_prop_raw_bytes_of_val.
  Qed.

  #[global] Instance has_type_ptr_valid_ptr_observe ty p :
    Observe (valid_ptr p) (has_type (Vptr p) (Tptr ty)).
  Proof. rewrite has_type_ptr'. apply _. Qed.
End has_type.

#[global] Notation "'validP<' ty > v" := (has_type v ty%cpp_type)
  (at level 30, ty at level 20, v at level 1, format "validP< ty >  v") : bi_scope.
