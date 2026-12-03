(*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)

(** * Temporary copies of objects at function calls

C++ lets the implementation copy some objects when a function call
returns them or passes them by value ([class.temporary]/3). The condition
is on the class: at least one eligible copy or move constructor, each such
constructor trivial, and a destructor that is trivial or deleted. The
implementation can then construct the return value in a temporary and
initialize the result object from it with the eligible trivial constructor,
for example to return the object in registers. The temporary has a
different address, thus a pointer to it (for example a [this] that the
constructor stored) does not point to the result object.

This file defines:
- [pass_by_temporary tu ty]: cpp2v's flag for this condition;
- [objval] and [valR]: the state of a trivially copyable object, as a tree of
  scalar values;
- [relocate ty src dst Q]: the copy of the object at [src] into [dst], after
  which the lifetime of [src] ends;
- [Relocatable R ty]: [R] is a [Rep] that such a copy keeps.

[init_receive] (in [call.v]) uses [relocate] for the result of a call.
*)
Require Import skylabs.iris.extra.proofmode.proofmode.
Require Import skylabs.lang.cpp.syntax.
Require Import skylabs.lang.cpp.semantics.
Require Import skylabs.lang.cpp.logic.pred.
Require Import skylabs.lang.cpp.logic.arr.
Require Import skylabs.lang.cpp.logic.heap_pred.

#[local] Set Printing Coercions.
Implicit Types (σ : genv) (p : ptr) (o : offset).

(** [pass_by_temporary tu ty] is [true] if the implementation can make a
    temporary copy of an object of type [ty] when a function call returns it
    or passes it by value ([class.temporary]/3). cpp2v computes the flag
    (see [s_pass_by_temporary]). Only class types can have the flag: a
    scalar result has no address that the program can see before the
    copy. *)
Definition pass_by_temporary (tu : translation_unit) (ty : type) : bool :=
  match drop_qualifiers ty with
  | Tnamed cls =>
      match tu.(types) !! cls with
      | Some (Gstruct s) => s.(s_pass_by_temporary)
      | Some (Gunion u) => u.(u_pass_by_temporary)
      | Some (Gopaque o) => o.(o_pass_by_temporary)
      | _ => false
      end
  | _ => false
  end.

(** [objval] is the state of an object of a trivially copyable type: the
    values of its scalar subobjects, in the order of [valR]. [OVunion]
    gives the active member of a union, if there is one. *)
Inductive objval : Type :=
| OVscalar (v : val)
| OVagg (ovs : list objval)
| OVunion (active : option (nat * objval)).

Section valR.
  Context `{Σ : cpp_logic} {σ : genv}.

  (** The type that a scalar subobject stores its value at. *)
  Definition scalar_type (ty : Rtype) : Rtype :=
    match ty with
    | Trv_ref t => Tref t
    | t => t
    end.

  (** The direct subobjects of an object of class [cls]: its bases, then its
      fields, each with its offset, ownership and type. This is the order
      of [struct_defR]. *)
  Definition struct_slots (cls : globname) (s : Struct) (q : cQp.t)
      : list (offset * cQp.t * Rtype) :=
    map (fun b => (_base cls b.1, q, Tnamed b.1)) s.(s_bases) ++
    map (fun m => let qt := mut_type m q in
                  (_field (Field cls m.(mem_name)), qt.1, qt.2)) s.(s_fields).

  (** [valR q ty ov] is ownership [q] of an object of type [ty] whose state is
      [ov]. Its shape follows [anyR] (see [typeR]), with a value for each
      scalar subobject. A scalar subobject holds a value related to its value
      in [ov] ([tptsto_fuzzyR]): a copy writes the same bits, thus the copy
      holds a value related to the same value. It is [False] for a class with a vtable (a trivially
      copyable class has no virtual functions), for an opaque record, and
      for types without objects. The recursion is on [ov]. *)
  Fixpoint valR_def (q : cQp.t) (ty : Rtype) (ov : objval) {struct ov} : Rep :=
    let '(cv, ty) := decompose_type ty in
    let q := qualify cv q in
    match ty with
    | Tnum _ _ | Tbool | Tvoid | Tchar_ _ | Tfloat_ _ | Tnullptr
    | Tptr _ | Tref _ | Trv_ref _ | Tenum _ | Tmember_pointer _ _
    | Tarch _ _ | Trealigned _ _ =>
        match ov with
        | OVscalar v => tptsto_fuzzyR (scalar_type ty) q v
        | _ => False
        end
    | Tnamed cls =>
        match σ.(genv_tu).(types) !! cls with
        | Some (Gstruct s) =>
            match ov with
            | OVagg ovs =>
                if has_vtable s then False
                else
                  (fix go (ovs : list objval) (sl : list (offset * cQp.t * Rtype)) : Rep :=
                     match ovs, sl with
                     | [], [] => emp
                     | ov :: ovs, (o, q', t) :: sl => o |-> valR_def q' t ov ** go ovs sl
                     | _, _ => False
                     end) ovs (struct_slots cls s q) **
                  structR cls q
            | _ => False
            end
        | Some (Gunion u) =>
            match ov with
            | OVunion None => unionR cls q None
            | OVunion (Some (i, ov)) =>
                match u.(u_fields) !! i with
                | Some m =>
                    let qt := mut_type m q in
                    unionR cls q (Some i) **
                    _field (Field cls m.(mem_name)) |-> valR_def qt.1 qt.2 ov
                | None => False
                end
            | _ => False
            end
        | _ => False
        end
    | Tarray ety n =>
        match ov with
        | OVagg ovs =>
            [| lengthN ovs = n |] **
            arrR ety ((fix go (ovs : list objval) : list Rep :=
                         match ovs with
                         | [] => []
                         | ov :: ovs => valR_def q ety ov :: go ovs
                         end) ovs)
        | _ => False
        end
    | _ => False
    end%I.
End valR.

(** [valR] is sealed: the automation must not unfold it by [simpl]. The
    lemmas [valR_struct], [valR_union] and [valR_scalar] unfold it. *)
mlock Definition valR `{Σ : cpp_logic} {σ : genv} : cQp.t -> Rtype -> objval -> Rep :=
  valR_def.

(** [relocate ty src dst Q] copies the object of type [ty] at [src] into
    [dst] with the eligible trivial constructor, then ends the lifetime of the
    object at [src] (its destructor is trivial, or deleted and thus never
    called) and then acts like [Q].

    A trivial copy or move constructor copies each base and member
    ([class.copy.ctor]), thus each scalar value and the active member of each
    union. Pointer values keep their provenance.

    The caller gives full ownership ([1], possibly <<const>>) of the object at
    [src]: after the copy nothing can own it. The caller gets the same
    ownership of the object at [dst]. The storage of [src] goes back to the
    abstract machine, as the storage of [dst] came from it.

    A chain of temporaries ([class.temporary]/3.4) gives the same states as
    one copy, because each temporary is dead after the next copy and no
    pointer to it exists that the program can use. *)
Definition relocate `{Σ : cpp_logic, σ : genv} (ty : type) (src dst : ptr) (Q : mpred) : mpred :=
  Exists (c : bool) (ov : objval),
    let q := cQp.mk c 1 in
    src |-> valR q ty ov ** (dst |-> valR q ty ov -* Q).
#[global] Arguments relocate {_ _ _ _} _ _ _ _ : assert.

(** [Relocatable R ty] states that [relocate] keeps [R]: an object of type
    [ty] that [R] describes is described by [R] after a copy to another
    address. A [Rep] that refers to its own address (for example a [Rep] that
    states that a field points to the object) is not [Relocatable]. *)
Class Relocatable `{Σ : cpp_logic, σ : genv} (R : Rep) (ty : type) : Prop :=
  relocatable : forall src dst : ptr,
    src |-> R |--
    Exists (c : bool) (ov : objval),
      src |-> valR (cQp.mk c 1) ty ov **
      (dst |-> valR (cQp.mk c 1) ty ov -* dst |-> R).
#[global] Hint Mode Relocatable - - - - + + : typeclass_instances.
(* [R] comes before [ty]: an instance for a class template can then fix its
   parameters from [R], and the type is only compared. *)

Section relocate.
  Context `{Σ : cpp_logic, σ : genv}.

  Lemma relocate_frame ty (src dst : ptr) (Q Q' : mpred) :
    Q -* Q' |-- relocate ty src dst Q -* relocate ty src dst Q'.
  Proof.
    rewrite /relocate. iIntros "K (%c & %ov & S & W)".
    iExists c, ov. iFrame "S". iIntros "D". iApply "K". by iApply "W".
  Qed.

  Lemma relocate_intro ty R `{!Relocatable R ty} (src dst : ptr) (Q : mpred) :
    src |-> R ** (dst |-> R -* Q) |-- relocate ty src dst Q.
  Proof.
    rewrite /relocate. iIntros "[R K]".
    iDestruct (relocatable (R:=R) (ty:=ty) with "R") as (c ov) "[S W]".
    iExists c, ov. iFrame "S". iIntros "D". iApply "K". by iApply "W".
  Qed.

  #[global] Instance valR_relocatable c ty ov :
    Relocatable (valR (cQp.mk c 1) ty ov) ty.
  Proof.
    intros src dst. iIntros "S". iExists c, ov. iFrame "S". by iIntros "$".
  Qed.
End relocate.

(** ** Unfolding [valR]

    [valR_struct], [valR_union] and [valR_scalar] unfold [valR] at a known
    type. [Relocatable] instances for client [Rep]s use them: rewrite the
    lookup with [glob_def_genv_compat_struct], then [valR_slots] computes on
    the concrete fields. *)
Section valR_unfold.
  Context `{Σ : cpp_logic} {σ : genv}.

  Fixpoint valR_slots (ovs : list objval) (sl : list (offset * cQp.t * Rtype)) : Rep :=
    match ovs, sl with
    | [], [] => emp
    | ov :: ovs, (o, q, t) :: sl => o |-> valR q t ov ** valR_slots ovs sl
    | _, _ => False
    end%I.

  Lemma valR_struct cls s q ovs :
    glob_def σ cls = Some (Gstruct s) ->
    has_vtable s = false ->
    valR q (Tnamed cls) (OVagg ovs) -|-
    valR_slots ovs (struct_slots cls s q) ** structR cls q.
  Proof.
    rewrite /glob_def => Hs Hv. rewrite {1}valR.unlock /= Hs Hv qualify_mut.
    f_equiv. generalize (struct_slots cls s q). clear.
    induction ovs as [|ov ovs IH] => -[|[[o q'] t] sl] //=.
    by rewrite IH valR.unlock.
  Qed.

  Lemma valR_union cls u q i ov m :
    glob_def σ cls = Some (Gunion u) ->
    u.(u_fields) !! i = Some m ->
    valR q (Tnamed cls) (OVunion (Some (i, ov))) -|-
    unionR cls q (Some i) **
    _field (Field cls m.(mem_name)) |-> valR (mut_type m q).1 (mut_type m q).2 ov.
  Proof. rewrite /glob_def => Hu Hm. rewrite !valR.unlock /=. by rewrite Hu Hm. Qed.

  Lemma valR_union_none cls u q :
    glob_def σ cls = Some (Gunion u) ->
    valR q (Tnamed cls) (OVunion None) -|- unionR cls q None.
  Proof. rewrite /glob_def => Hu. rewrite valR.unlock /=. by rewrite Hu. Qed.

  (** [valR_leaf_type ty] is the type at which [valR] stores a scalar of
      unqualified type [ty]. *)
  Definition valR_leaf_type (ty : Rtype) : option Rtype :=
    match ty with
    | Tnum _ _ | Tbool | Tvoid | Tchar_ _ | Tfloat_ _ | Tnullptr
    | Tptr _ | Tref _ | Trv_ref _ | Tenum _ | Tmember_pointer _ _
    | Tarch _ _ | Trealigned _ _ => Some (scalar_type ty)
    | _ => None
    end.

  Lemma valR_scalar q ty ty' v :
    valR_leaf_type ty = Some ty' ->
    valR q ty (OVscalar v) -|- tptsto_fuzzyR ty' q v.
  Proof. rewrite valR.unlock. by destruct ty => //= -[<-]; rewrite qualify_mut. Qed.

  (** [primR] at [src] gives its value to a copy at [dst]. *)
  Lemma primR_relocate (src dst : ptr) ty q v :
    src |-> primR ty q v |--
    src |-> tptsto_fuzzyR ty q v **
    (dst |-> tptsto_fuzzyR ty q v -* dst |-> primR ty q v).
  Proof.
    rewrite primR.unlock initializedR.unlock.
    rewrite !_at_sep !_at_only_provable !_at_pureR.
    iIntros "(%Hr & #T & $)". iIntros "D". by iFrame "#%".
  Qed.
End valR_unfold.

(** ** Taking an object apart for [relocate]

    [take_valR q ty p k] takes the object of type [ty] at [p] and gives its
    state to [k]. [take_slots p sl k] does this for each slot of [sl] in turn.
    The automation proves these from the atoms that describe the object
    ([structR], then [primR] or another scalar atom for each scalar
    subobject), so each value comes from an atom and needs no choice. All of
    the source is taken before the destination is given, as [relocate]
    requires ([init_receive_take] in [call.v]). *)
Section take.
  Context `{Σ : cpp_logic} {σ : genv}.

  Definition take_valR (q : cQp.t) (ty : Rtype) (p : ptr) (k : objval -> mpred) : mpred :=
    Exists ov, p |-> valR q ty ov ** k ov.

  Fixpoint take_slots (p : ptr) (sl : list (offset * cQp.t * Rtype))
      (k : list objval -> mpred) : mpred :=
    match sl with
    | [] => k []
    | (o, q, t) :: sl =>
        take_valR q t (p ,, o) (fun ov => take_slots p sl (fun ovs => k (ov :: ovs)))
    end.

  Lemma take_slots_sound (p : ptr) sl k :
    take_slots p sl k |-- Exists ovs, p |-> valR_slots ovs sl ** k ovs.
  Proof.
    induction sl as [|[[o q] t] sl IH] in k |- *; simpl.
    - iIntros "K". iExists []. rewrite /= _at_emp. by iFrame.
    - rewrite /take_valR. iIntros "(%ov & V & R)".
      iDestruct (IH with "R") as (ovs) "[S K]".
      iExists (ov :: ovs). rewrite /= _at_sep _at_offsetR. iFrame.
  Qed.

  Lemma take_valR_struct cls s q (p : ptr) k :
    glob_def σ cls = Some (Gstruct s) ->
    has_vtable s = false ->
    p |-> structR cls q ** take_slots p (struct_slots cls s q) (fun ovs => k (OVagg ovs))
    |-- take_valR q (Tnamed cls) p k.
  Proof.
    move=> Hs Hv. rewrite /take_valR. iIntros "[S T]".
    iDestruct (take_slots_sound with "T") as (ovs) "[V K]".
    iExists (OVagg ovs). iFrame "K".
    rewrite (valR_struct _ s) // _at_sep. iFrame.
  Qed.

  Lemma take_valR_scalar q ty ty' (p : ptr) v k :
    valR_leaf_type ty = Some ty' ->
    p |-> tptsto_fuzzyR ty' q v ** k (OVscalar v) |-- take_valR q ty p k.
  Proof.
    move=> H. rewrite /take_valR. iIntros "[V K]". iExists (OVscalar v).
    rewrite valR_scalar //. iFrame.
  Qed.

  (** A [Relocatable] instance from [take_valR]: for a client [Rep] [R] of a
      class, unfold [R] and let the automation take the object apart and
      build [R] again at [dst]. *)
  Lemma relocatable_take (R : Rep) cls q :
    cQp.frac q = 1%Qp ->
    (forall src dst : ptr,
       src |-> R |-- take_valR q (Tnamed cls) src
                       (fun ov => dst |-> valR q (Tnamed cls) ov -* dst |-> R)) ->
    Relocatable R (Tnamed cls).
  Proof.
    destruct q as [c f]; simpl => -> H src dst.
    rewrite H /take_valR. iIntros "(%ov & V & K)". iExists c, ov. iFrame.
  Qed.

  (** An uninitialized or unknown scalar: the copy has the same (unknown)
      value, so [k] must hold for every value. *)
  Lemma take_valR_anyR q ty ty' (p : ptr) k :
    valR_leaf_type ty = Some ty' ->
    is_value_type ty' ->
    decompose_type ty' = (QM, ty') ->
    erase_qualifiers ty' = ty' ->
    p |-> anyR ty' q ** (Forall v, k (OVscalar v)) |-- take_valR q ty p k.
  Proof.
    move=> H Hv Hd He. rewrite /take_valR (anyR_tptstoR_val _ _ Hv) Hd He qualify_mut.
    rewrite _at_exists. iIntros "[(%v & A) K]". iExists (OVscalar v).
    rewrite valR_scalar // -tptsto_fuzzyR_intro. iFrame "A". iApply "K".
  Qed.
End take.
