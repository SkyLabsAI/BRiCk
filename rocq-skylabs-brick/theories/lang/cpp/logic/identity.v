(*
 * Copyright (c) 2020-2023 BlueRock Security, Inc.
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)

(** * Object identities during construction and destruction

The identity tokens ([derivationR]) of an object and of its subobjects, and
the transitions that constructors and destructors make on them. Shared by
the constructor and destructor rules ([func.v]) and the destruction of
complete objects with virtual bases ([destroy.v]).
*)
Require Import elpi.apps.locker.locker.
Require Import skylabs.iris.extra.proofmode.proofmode.
Require Import skylabs.iris.extra.bi.errors.
Require Import skylabs.lang.cpp.syntax.
Require Import skylabs.lang.cpp.semantics.
Require Import skylabs.lang.cpp.logic.pred.
Require Import skylabs.lang.cpp.logic.path_pred.
Require Import skylabs.lang.cpp.logic.heap_pred.

#[local] Arguments ERROR {_ _} _%_bs.

(** ** Aggregate identity *)
(**
[settle_path settled path] is the path of an identity token: [path] for a
settled token, and [nil] for an unsettled one.  A token with the empty path
gives virtual dispatch nothing to dispatch on ([resolve_virtual] requires a
non-empty path), so an unsettled subobject supports conversions but no virtual
calls.  [struct_defR] holds such tokens before construction, and
[derivationR_forget] produces them.
*)
Definition settle_path (settled : bool) (path : list globname) : list globname :=
  if settled then path else nil.

(**
Part of [derivationsR path cls], but indexed by fuel [f].

TODO: Replace this with a version that is built by well-founded
recursion.
*)
#[local]
Definition derivationsR' `{Σ : cpp_logic, σ : genv} (tu : translation_unit) (q : cQp.t)
    (settled : bool) :=
  fix derivationsR' (f : nat) (include_base : bool) (cls : globname) (path : list globname) : Rep :=
  match f with
  | 0 => ERROR "derivationsR: no fuel"
  | S f =>
    match tu.(types) !! cls with
    | Some (Gstruct st) =>
      (if include_base && has_vtable st then derivationR cls (settle_path settled path) q else emp) **
      [** list] b ∈ st.(s_bases),
      let base := b.1 in
      _base cls base |-> derivationsR' f true base (path ++ [base])
    | Some (Gvstruct vs) =>
      (* A class with virtual bases always has a vtable pointer. Its
         virtual bases are not at static offsets: see [vbases_identity]. *)
      (if include_base then derivationR cls (settle_path settled path) q else emp) **
      [** list] b ∈ vs.(vs_struct).(s_bases),
      let base := b.1 in
      _base cls base |-> derivationsR' f true base (path ++ [base])
    | _ => ERROR "derivationsR: not a structure"
    end
  end.

(**
[this |-> derivationsR tu include_base cls path q] is all of the
object identities of the [this] object (of type [cls]) where the most
derived class is reached from [cls] using [path]. For example,
consider the following:
<<
class A {};
class B : public A {};
class C : public B {};
>>
here, [derivationsR true "::B" ["::C"] q] produces:
[[
derivationR "::B" ["::C","::B"] q **
_base "::B" "::A" |-> derivationR "::A" ["::C","::B","::A"] q
]]

while [derivationsR true "::C" [] q] produces all the identities for
<<A>>, <<B>> and <<C>>:
[[
derivationR "::C" ["::C"] q **
_base "::C" "::B" |-> derivationR true "::B" ["::C"] q
]]
*)
Definition derivationsR `{Σ : cpp_logic, σ : genv} (tu : translation_unit)
    (include_base : bool) (cls : globname) (path : list globname) (q : cQp.t) : Rep :=
  (**
  The number of global entries is an upper bound on the height of the
  derivation tree.
  *)
  let size := NM.cardinal σ.(genv_tu).(types) in
  derivationsR' tu q true size include_base cls path.

(**
[this |-> unsettledR tu include_base cls q] is the identity tokens of the
[this] object (of type [cls]) and of its bases, all *unsettled*: each has the
empty path (see [settle_path]), so no virtual call through them is possible.
A base subobject is in this state after its own constructor returns and
before the enclosing constructor sets the identity of the whole object
([wp_init_identity]), and in a destructor from the end of the member
destruction until right before that base's destructor ([wp_settle_identity]).
*)
Definition unsettledR `{Σ : cpp_logic, σ : genv} (tu : translation_unit)
    (include_base : bool) (cls : globname) (q : cQp.t) : Rep :=
  let size := NM.cardinal σ.(genv_tu).(types) in
  derivationsR' tu q false size include_base cls [].

Section derivationsR.
  Context `{Σ : cpp_logic, σ : genv}.

  Lemma derivationsR'_sub_module tu tu' q settled f include_base cls path :
    sub_module tu tu' ->
    derivationsR' tu q settled f include_base cls path
    |-- derivationsR' tu' q settled f include_base cls path.
  Proof.
    intros Hsub.
    move: include_base cls path. induction f; intros; cbn; first done.
    destruct (tu.(types) !! cls) as [[]|] eqn:Hcls;
      try by rewrite {1}ERROR_elim; apply bi.False_elim.
    - rewrite (sub_module_preserves_gstruct _ _ _ _ Hsub Hcls).
      f_equiv. f_equiv=>_ b. f_equiv. apply IHf.
    - rewrite (sub_module_preserves_gvstruct _ _ _ _ Hsub Hcls).
      f_equiv. f_equiv=>_ b. f_equiv. apply IHf.
  Qed.

  Lemma derivationsR_sub_module tu tu' q include_base cls path :
    sub_module tu tu' ->
    derivationsR tu q include_base cls path
    |-- derivationsR tu' q include_base cls path.
  Proof. apply derivationsR'_sub_module. Qed.

  (* [supports_with_fuel tu cls f] states that [f] is sufficient fuel to cover
     the entire class hierarchy of [cls] within the translation unit [tu].

     This is the pure part of [derivationsR] *)
  Inductive supports_with_fuel (tu : translation_unit) (cls : globname) : nat -> Prop :=
  | supports_S {f st}
      (_ : tu.(types) !! cls = Some (Gstruct st))
      (_ : List.Forall (fun b => supports_with_fuel tu b.1 f) st.(s_bases))
    : supports_with_fuel tu cls (S f)
  | supports_S_v {f vs}
      (_ : tu.(types) !! cls = Some (Gvstruct vs))
      (_ : List.Forall (fun b => supports_with_fuel tu b.1 f) vs.(vs_struct).(s_bases))
    : supports_with_fuel tu cls (S f).

  Lemma supports_big_op (PROP : bi) tu cls st f :
    (tu.(types) !! cls = Some (Gstruct st)) ->
    ([∗list] b ∈ st.(s_bases) , [| supports_with_fuel tu b.1 f |]) |-@{PROP} [| supports_with_fuel tu cls (S f) |].
  Proof.
    intros.
    iPureIntro. intros.
    econstructor; eauto.
    apply List.Forall_forall. intros.
    apply list_elem_of_In in H1.
    apply list_elem_of_lookup_1 in H1.
    destruct H1.
    eapply H0; eauto.
  Qed.

  Lemma supports_big_op_v (PROP : bi) tu cls vs f :
    (tu.(types) !! cls = Some (Gvstruct vs)) ->
    ([∗list] b ∈ vs.(vs_struct).(s_bases) , [| supports_with_fuel tu b.1 f |])
    |-@{PROP} [| supports_with_fuel tu cls (S f) |].
  Proof.
    intros.
    iPureIntro. intros.
    eapply supports_S_v; eauto.
    apply List.Forall_forall. intros.
    apply list_elem_of_In in H1.
    apply list_elem_of_lookup_1 in H1.
    destruct H1.
    eapply H0; eauto.
  Qed.

  Lemma derivationsR'_ok tu tu' (sub : sub_module tu tu') :
    forall settled f f' mdc (p : ptr) cls include_base q,
    f <= f' ->
        p |-> derivationsR' tu q settled f include_base cls mdc
    |-- p |-> derivationsR' tu' q settled f' include_base cls mdc ** [| supports_with_fuel tu cls f |].
  Proof.
    induction f; rewrite /derivationsR' /=; intros; try iIntros "[]".
    destruct f'; try lia.
    destruct (tu.(types) !! cls) as [[]|] eqn:Hcls; try by iIntros "[]".
    1: erewrite sub_module_preserves_gstruct; eauto.
    2: erewrite sub_module_preserves_gvstruct; eauto.
    all: rewrite !_at_sep.
    all: rewrite -!bi.sep_assoc.
    all: iIntros "[X Y]"; iSplitL "X";
      [ by case_match; try rewrite _at_emp; eauto | ].
    1: rewrite -supports_big_op; eauto.
    2: rewrite -supports_big_op_v; eauto.
    all: rewrite !_at_big_sepL -big_sepL_sep; iRevert "Y"; iApply big_sepL_mono.
    all: intros; rewrite !_at_offsetR; rewrite (IHf f'); last lia; eauto.
  Qed.

  Lemma derivationsR_ok tu tu' (sub : sub_module tu tu') :
    forall mdc (p : ptr) cls include_base q,
        p |-> derivationsR tu include_base cls mdc q
    |-- p |-> derivationsR tu' include_base cls mdc q ** [| supports_with_fuel tu cls (NM.cardinal (types $ genv_tu σ)) |].
  Proof. intros; by apply derivationsR'_ok; eauto. Qed.

  Lemma unsettledR_ok tu tu' (sub : sub_module tu tu') :
    forall (p : ptr) cls include_base q,
        p |-> unsettledR tu include_base cls q
    |-- p |-> unsettledR tu' include_base cls q ** [| supports_with_fuel tu cls (NM.cardinal (types $ genv_tu σ)) |].
  Proof. intros; by apply derivationsR'_ok; eauto. Qed.

  Lemma derivationsR'_ok_supports tu tu' (sub : sub_module tu tu') :
    forall cls f, supports_with_fuel tu cls f ->
             forall settled f' mdc (p : ptr) include_base q, f <= f' ->
        p |-> derivationsR' tu q settled f include_base cls mdc
    -|- p |-> derivationsR' tu' q settled f' include_base cls mdc.
  Proof.
    refine (fix rec cls f X {struct X} :=
              match X with
              | supports_S _ _ e f0 => _
              | supports_S_v _ _ e f0 => _
              end); simpl; intros.
    all: destruct f'; try lia; simpl; rewrite e.
    1: erewrite sub_module_preserves_gstruct; eauto.
    2: erewrite sub_module_preserves_gvstruct; eauto.
    all: rewrite !_at_sep !_at_big_sepL; f_equiv.
    all: induction f0; simpl; eauto.
    all: rewrite IHf0 !_at_offsetR; f_equiv.
    all: iApply rec; eauto; lia.
  Qed.

  Lemma derivationsR_ok_supports tu tu' (sub : sub_module tu tu') :
    forall cls, supports_with_fuel tu cls (NM.cardinal (types (genv_tu σ))) ->
             forall mdc (p : ptr) include_base q,
        p |-> derivationsR tu include_base cls mdc q
    -|- p |-> derivationsR tu' include_base cls mdc q.
  Proof.
    intros.
    rewrite /derivationsR.
    eapply derivationsR'_ok_supports; eauto.
  Qed.

  Lemma unsettledR_ok_supports tu tu' (sub : sub_module tu tu') :
    forall cls, supports_with_fuel tu cls (NM.cardinal (types (genv_tu σ))) ->
             forall (p : ptr) include_base q,
        p |-> unsettledR tu include_base cls q
    -|- p |-> unsettledR tu' include_base cls q.
  Proof.
    intros.
    rewrite /unsettledR.
    eapply derivationsR'_ok_supports; eauto.
  Qed.

End derivationsR.

(* conveniences for the common pattern *)
Notation init_derivationR cls path q :=
  (derivationR cls%_cpp_name (path%_cpp_name ++ [cls%_cpp_name]) q).

(**
The identity of an object of class [cls] goes through these states:

- During construction, each base constructor returns its base's identity
  settled with that base as most-derived class.  [wp_unsettle_identity]
  makes it unsettled right away, before the temporaries of the base's
  initializer are destroyed, and [wp_init_identity] settles the identity
  of the whole object only after all bases are initialized.  In between, a
  virtual call through an already-built base is undefined: from the
  constructor's own ctor-initializer ([class.base.init]/18), including the
  destructors of a base initializer's temporaries, or from a later
  base's constructor, of which the earlier base is no base
  ([class.cdtor]/4).  Compilers disagree there: Clang writes the derived
  class's vptrs before a base initializer that mentions [this], GCC after
  all bases.  So the rules allow no dispatch.
- During destruction, the members are destroyed with the identity settled
  for [cls] ([class.cdtor]/4 makes calls from member destructors dispatch in
  [cls]).  Then [wp_revert_identity] unsettles every base, and right before
  each base's destructor [wp_settle_identity] settles that base's identity
  with the base as most-derived class.  A call through a base whose
  destructor has not started yet, from the destructor of another base, is
  undefined ([class.cdtor]/4).

Unsettled tokens still witness the subobjects for conversions, which need no
identity.
*)

(**
[wp_init_identity this tu cls Q] sets the identity of [this] (of class
[cls]) and of all its bases (transitively), which must be unsettled, to
[cls] as most-derived class.
*)
Definition wp_init_identity `{Σ : cpp_logic, σ : genv} (p : ptr) (tu : translation_unit)
    (cls : globname) (Q : mpred) : mpred :=
  p |-> unsettledR tu false cls 1$m **
  (p |-> derivationsR tu true cls [cls] 1$m -* Q).

(**
[wp_unsettle_identity this tu b Q] runs right after the constructor of the
base subobject [this] (of class [b]) returns: it takes the identity that
constructor established, with [b] as most-derived class, and makes it
unsettled.
*)
Definition wp_unsettle_identity `{Σ : cpp_logic, σ : genv} (p : ptr) (tu : translation_unit)
    (b : globname) (Q : mpred) : mpred :=
  p |-> derivationsR tu true b [b] 1$m **
  (p |-> unsettledR tu true b 1$m -* Q).

(**
[wp_revert_identity this tu cls Q] runs in the destructor of [this] (of
class [cls]) after the members are destroyed: it takes the identity of
[this] and of its bases, with [cls] as most-derived class, drops [cls]'s own
token, and leaves the bases unsettled.
*)
Definition wp_revert_identity `{Σ : cpp_logic, σ : genv} (p : ptr) (tu : translation_unit)
    (cls : globname) (Q : mpred) : mpred :=
  p |-> derivationsR tu true cls [cls] 1$m **
  (p |-> unsettledR tu false cls 1$m -* Q).

(**
[wp_settle_identity this tu b Q] runs in a destructor right before the
destructor of the base subobject [this] (of class [b]): it settles the
identity of [this] and its bases with [b] as most-derived class, which is
what [b]'s destructor expects.
*)
Definition wp_settle_identity `{Σ : cpp_logic, σ : genv} (p : ptr) (tu : translation_unit)
    (b : globname) (Q : mpred) : mpred :=
  p |-> unsettledR tu true b 1$m **
  (p |-> derivationsR tu true b [b] 1$m -* Q).

Section with_cpp.
  Context `{Σ : cpp_logic, σ : genv}.
  Implicit Types (p : ptr) (Q : mpred).

  Lemma wp_init_identity_frame p tu tu' cls Q Q' :
    sub_module tu tu' ->
    Q' -* Q |-- wp_init_identity p tu cls Q' -* wp_init_identity p tu' cls Q.
  Proof.
    rewrite /wp_init_identity.
    iIntros (sub) "Q [X Y]".
    iDestruct (unsettledR_ok with "X") as "[X %]"; eauto.
    iFrame.
    iIntros "X". iApply "Q".
    iApply "Y".
    iApply derivationsR_ok_supports; eauto.
  Qed.

  Lemma wp_unsettle_identity_frame p tu tu' cls Q Q' :
    sub_module tu tu' ->
    Q' -* Q |-- wp_unsettle_identity p tu cls Q' -* wp_unsettle_identity p tu' cls Q.
  Proof.
    rewrite /wp_unsettle_identity.
    iIntros (sub) "Q [X Y]".
    iDestruct (derivationsR_ok with "X") as "[X %]"; eauto.
    iFrame.
    iIntros "X". iApply "Q".
    iApply "Y".
    iApply unsettledR_ok_supports; eauto.
  Qed.

  Lemma wp_revert_identity_frame p tu tu' cls Q Q' :
    sub_module tu tu' ->
    Q' -* Q |-- wp_revert_identity p tu cls Q' -* wp_revert_identity p tu' cls Q.
  Proof.
    rewrite /wp_revert_identity.
    iIntros (sub) "Q [X Y]".
    iDestruct (derivationsR_ok with "X") as "[X %]"; eauto.
    iFrame.
    iIntros "X". iApply "Q".
    iApply "Y".
    iApply unsettledR_ok_supports; eauto.
  Qed.

  Lemma wp_settle_identity_frame p tu tu' cls Q Q' :
    sub_module tu tu' ->
    Q' -* Q |-- wp_settle_identity p tu cls Q' -* wp_settle_identity p tu' cls Q.
  Proof.
    rewrite /wp_settle_identity.
    iIntros (sub) "Q [X Y]".
    iDestruct (unsettledR_ok with "X") as "[X %]"; eauto.
    iFrame.
    iIntros "X". iApply "Q".
    iApply "Y".
    iApply derivationsR_ok_supports; eauto.
  Qed.

  (** sanity check that initialization and revert are inverses *)
  Lemma wp_init_revert p tu cls Q :
    let REQ := p |-> unsettledR tu false cls 1$m in
    REQ ** Q
    |-- wp_init_identity p tu cls (wp_revert_identity p tu cls (REQ ** Q)).
  Proof.
    rewrite /wp_revert_identity/wp_init_identity.
    iIntros "[$ $] $ $".
  Qed.

  (** and so are unsettling and settling a base *)
  Lemma wp_unsettle_settle p tu b Q :
    let REQ := p |-> derivationsR tu true b [b] 1$m in
    REQ ** Q
    |-- wp_unsettle_identity p tu b (wp_settle_identity p tu b (REQ ** Q)).
  Proof.
    rewrite /wp_unsettle_identity/wp_settle_identity.
    iIntros "[$ $] $ $".
  Qed.
End with_cpp.

(** ** Identity of virtual bases

A virtual base is not at a static offset from the object, so [derivationsR]
does not reach it: [vbase_ptr] locates it. Its identity goes through the same
states as the identity of a non-virtual base, set by the constructors and
destructors of every class that has it as a virtual base, not only of the
most-derived class ([class.cdtor]/4, the construction vtables of the Itanium
ABI). Settled by a constructor or destructor of [phase], its path is
[[phase; vb]]: a virtual step from [phase], then the non-virtual bases of
[vb]. Virtual dispatch through such a path is [dispatch.vdispatch].
*)

(** The identity of the virtual base [vb], settled by [phase], and unsettled. *)
Definition vbase_settledR `{Σ : cpp_logic, σ : genv} (tu : translation_unit)
    (phase vb : globname) : Rep :=
  derivationsR tu true vb [phase; vb] 1$m.
Definition vbase_unsettledR `{Σ : cpp_logic, σ : genv} (tu : translation_unit)
    (vb : globname) : Rep :=
  unsettledR tu true vb 1$m.

(** The identity of the virtual base [vb] when a constructor or destructor of
    a class that has [vb] as a virtual base starts or returns: [vb] is its own
    most-derived class, as its own constructor leaves it. Thus specifications
    of such constructors and destructors use the usual [Rep] of [vb]. *)
Definition vbase_ownR `{Σ : cpp_logic, σ : genv} (tu : translation_unit)
    (vb : globname) : Rep :=
  derivationsR tu true vb [vb] 1$m.

(**
[vbases_identity cls this from to vbs Q] exchanges, for each virtual base [vb]
in [vbs] of the [cls] object at [this], the identity [from vb] of [vb] for [to
vb], at the location of [vb].
*)
Definition vbases_identity `{Σ : cpp_logic, σ : genv} (cls : globname) (this : ptr)
    (from to : globname -> Rep) :=
  fix vbases_identity (vbs : list globname) (Q : mpred) : mpred :=
  match vbs with
  | nil => Q
  | vb :: vbs =>
    Exists pvb, vbase_ptr cls vb this pvb ** pvb |-> from vb **
    (pvb |-> to vb -* vbases_identity vbs Q)
  end.

(** The transitions of [wp_init_identity] and the others, extended to the
    virtual bases of the class. For a class without virtual bases, they are
    the same. *)
Definition wp_init_identity_all `{Σ : cpp_logic, σ : genv} (p : ptr) (tu : translation_unit)
    (cls : globname) (Q : mpred) : mpred :=
  wp_init_identity p tu cls
    (vbases_identity cls p (vbase_unsettledR tu) (vbase_settledR tu cls) (class_vbases tu cls) Q).

(** [wp_unsettle_identity_all] runs right after a constructor of [b]
    returns and [wp_settle_identity_all] right before a destructor of [b];
    there, the virtual bases of [b] have the identity [vbase_ownR] (see
    "Virtual bases at constructor and destructor boundaries" below). *)
Definition wp_unsettle_identity_all `{Σ : cpp_logic, σ : genv} (p : ptr) (tu : translation_unit)
    (b : globname) (Q : mpred) : mpred :=
  wp_unsettle_identity p tu b
    (vbases_identity b p (vbase_ownR tu) (vbase_unsettledR tu) (class_vbases tu b) Q).

Definition wp_revert_identity_all `{Σ : cpp_logic, σ : genv} (p : ptr) (tu : translation_unit)
    (cls : globname) (Q : mpred) : mpred :=
  wp_revert_identity p tu cls
    (vbases_identity cls p (vbase_settledR tu cls) (vbase_unsettledR tu) (class_vbases tu cls) Q).

Definition wp_settle_identity_all `{Σ : cpp_logic, σ : genv} (p : ptr) (tu : translation_unit)
    (b : globname) (Q : mpred) : mpred :=
  wp_settle_identity p tu b
    (vbases_identity b p (vbase_unsettledR tu) (vbase_ownR tu) (class_vbases tu b) Q).

(** ** Virtual bases at constructor and destructor boundaries

The constructor or destructor of a class [cls] with the virtual bases [vbs]
does not construct or destroy them, but it gets and gives back their
ownership: for example, a constructor can use a virtual base, because it is
constructed before any non-virtual base ([class.base.init]/13). When such a
constructor or destructor starts and when it returns, the identity of each
virtual base [vb] is [vbase_ownR], with [vb] as its own most-derived class.
Thus the specification can state the usual [Rep] of [vb], with the same
identity before and after the call.

The caller and the callee move the identity right next to the call:

- A constructor call: the caller settles the unsettled virtual bases with
  [vbase_ownR] after it evaluates the arguments ([wp_resettle_vbases]).
  The constructor unsettles them as its first step ([wp_unsettle_vbases])
  and settles them for [cls] with [wp_init_identity_all]; when it returns,
  it changes them from [cls] to [vbase_ownR] ([wp_leave_vbases]). The
  caller then unsettles them ([wp_unsettle_identity_all]), or, for a
  complete object, settles them for [cls] again ([wp_enter_vbases]).
- A destructor call: the caller settles the virtual bases with
  [vbase_ownR] ([wp_settle_identity_all], or [wp_leave_vbases] for a
  complete object). The destructor settles them for [cls] as its first step
  ([wp_enter_vbases]), and unsettles them with [wp_revert_identity_all];
  when it returns, it settles them with [vbase_ownR]
  ([wp_resettle_vbases]), and the caller unsettles them right after the
  return ([wp_unsettle_vbases]).

No code runs between the two halves of each pair, so no virtual call can
observe [vbase_ownR] there. In an implementation, the vtable pointer of a
virtual base can point to another vtable at these points: [vbase_ownR] is
only a logical state there.
*)
Definition wp_unsettle_vbases `{Σ : cpp_logic, σ : genv} (p : ptr) (tu : translation_unit)
    (cls : globname) (vbs : list globname) (Q : mpred) : mpred :=
  vbases_identity cls p (vbase_ownR tu) (vbase_unsettledR tu) vbs Q.

Definition wp_resettle_vbases `{Σ : cpp_logic, σ : genv} (p : ptr) (tu : translation_unit)
    (cls : globname) (vbs : list globname) (Q : mpred) : mpred :=
  vbases_identity cls p (vbase_unsettledR tu) (vbase_ownR tu) vbs Q.

Definition wp_enter_vbases `{Σ : cpp_logic, σ : genv} (p : ptr) (tu : translation_unit)
    (cls : globname) (vbs : list globname) (Q : mpred) : mpred :=
  vbases_identity cls p (vbase_ownR tu) (vbase_settledR tu cls) vbs Q.

Definition wp_leave_vbases `{Σ : cpp_logic, σ : genv} (p : ptr) (tu : translation_unit)
    (cls : globname) (vbs : list globname) (Q : mpred) : mpred :=
  vbases_identity cls p (vbase_settledR tu cls) (vbase_ownR tu) vbs Q.

Section with_cpp.
  Context `{Σ : cpp_logic, σ : genv}.
  Implicit Types (p : ptr) (Q : mpred).

  #[local] Notation fuel := (NM.cardinal (types (genv_tu σ))).

  Lemma class_vbases_sub tu tu' cls f :
    sub_module tu tu' -> supports_with_fuel tu cls f ->
    class_vbases tu' cls = class_vbases tu cls.
  Proof.
    intros Hsub Hs. rewrite /class_vbases. inversion Hs as [?? Hl|?? Hl]; subst.
    - by rewrite Hl (sub_module_preserves_gstruct _ _ _ _ Hsub Hl).
    - by rewrite Hl (sub_module_preserves_gvstruct _ _ _ _ Hsub Hl).
  Qed.

  Lemma vbases_identity_frame (from from' to to' : globname -> Rep) (S : globname -> Prop)
      (cls : globname) p (vbs : list globname) Q Q' :
    (forall (pvb : ptr) vb, pvb |-> from vb |-- pvb |-> from' vb ** [| S vb |]) ->
    (forall (pvb : ptr) vb, S vb -> pvb |-> to' vb |-- pvb |-> to vb) ->
    Q -* Q' |-- vbases_identity cls p from to vbs Q -* vbases_identity cls p from' to' vbs Q'.
  Proof.
    intros Hfrom Hto. elim: vbs Q Q' => [|vb vbs IH] Q Q' /=; first by iIntros "$".
    iIntros "HQ (%pvb & #V & F & W)". iExists pvb. iFrame "V".
    iDestruct (Hfrom with "F") as "[$ %]". iIntros "T".
    iApply (IH with "HQ"). iApply "W". by iApply Hto.
  Qed.

  Lemma vbases_identity_mono (from to : globname -> Rep) (cls : globname) p
      (vbs : list globname) Q Q' :
    Q -* Q' |-- vbases_identity cls p from to vbs Q -* vbases_identity cls p from to vbs Q'.
  Proof.
    apply (vbases_identity_frame _ _ _ _ (fun _ => True)).
    - iIntros (??) "$". done.
    - by iIntros (???) "$".
  Qed.

  Section transport.
    Context {tu tu'} (sub : sub_module tu tu').

    Lemma vbase_settledR_ok ph (pvb : ptr) vb :
      pvb |-> vbase_settledR tu ph vb
      |-- pvb |-> vbase_settledR tu' ph vb ** [| supports_with_fuel tu vb fuel |].
    Proof using sub. by apply derivationsR_ok. Qed.
    Lemma vbase_settledR_back ph (pvb : ptr) vb :
      supports_with_fuel tu vb fuel ->
      pvb |-> vbase_settledR tu' ph vb |-- pvb |-> vbase_settledR tu ph vb.
    Proof using sub. intros. by rewrite /vbase_settledR (derivationsR_ok_supports _ _ sub). Qed.
    Lemma vbase_unsettledR_ok (pvb : ptr) vb :
      pvb |-> vbase_unsettledR tu vb
      |-- pvb |-> vbase_unsettledR tu' vb ** [| supports_with_fuel tu vb fuel |].
    Proof using sub. by apply unsettledR_ok. Qed.
    Lemma vbase_unsettledR_back (pvb : ptr) vb :
      supports_with_fuel tu vb fuel ->
      pvb |-> vbase_unsettledR tu' vb |-- pvb |-> vbase_unsettledR tu vb.
    Proof using sub. intros. by rewrite /vbase_unsettledR (unsettledR_ok_supports _ _ sub). Qed.
    Lemma vbase_ownR_ok (pvb : ptr) vb :
      pvb |-> vbase_ownR tu vb
      |-- pvb |-> vbase_ownR tu' vb ** [| supports_with_fuel tu vb fuel |].
    Proof using sub. by apply derivationsR_ok. Qed.
    Lemma vbase_ownR_back (pvb : ptr) vb :
      supports_with_fuel tu vb fuel ->
      pvb |-> vbase_ownR tu' vb |-- pvb |-> vbase_ownR tu vb.
    Proof using sub. intros. by rewrite /vbase_ownR (derivationsR_ok_supports _ _ sub). Qed.
  End transport.

  Lemma wp_unsettle_vbases_frame p tu tu' cls vbs Q Q' :
    sub_module tu tu' ->
    Q -* Q' |-- wp_unsettle_vbases p tu cls vbs Q -* wp_unsettle_vbases p tu' cls vbs Q'.
  Proof.
    intros sub. apply (vbases_identity_frame _ _ _ _ (fun vb => supports_with_fuel tu vb fuel)).
    - intros. by apply (vbase_ownR_ok sub).
    - intros. by apply (vbase_unsettledR_back sub).
  Qed.

  Lemma wp_resettle_vbases_frame p tu tu' cls vbs Q Q' :
    sub_module tu tu' ->
    Q -* Q' |-- wp_resettle_vbases p tu cls vbs Q -* wp_resettle_vbases p tu' cls vbs Q'.
  Proof.
    intros sub. apply (vbases_identity_frame _ _ _ _ (fun vb => supports_with_fuel tu vb fuel)).
    - intros. by apply (vbase_unsettledR_ok sub).
    - intros. by apply (vbase_ownR_back sub).
  Qed.

  Lemma wp_enter_vbases_frame p tu tu' cls vbs Q Q' :
    sub_module tu tu' ->
    Q -* Q' |-- wp_enter_vbases p tu cls vbs Q -* wp_enter_vbases p tu' cls vbs Q'.
  Proof.
    intros sub. apply (vbases_identity_frame _ _ _ _ (fun vb => supports_with_fuel tu vb fuel)).
    - intros. by apply (vbase_ownR_ok sub).
    - intros. by apply (vbase_settledR_back sub).
  Qed.

  Lemma wp_leave_vbases_frame p tu tu' cls vbs Q Q' :
    sub_module tu tu' ->
    Q -* Q' |-- wp_leave_vbases p tu cls vbs Q -* wp_leave_vbases p tu' cls vbs Q'.
  Proof.
    intros sub. apply (vbases_identity_frame _ _ _ _ (fun vb => supports_with_fuel tu vb fuel)).
    - intros. by apply (vbase_settledR_ok sub).
    - intros. by apply (vbase_ownR_back sub).
  Qed.

  Lemma wp_init_identity_all_frame p tu tu' cls Q Q' :
    sub_module tu tu' ->
    Q' -* Q |-- wp_init_identity_all p tu cls Q' -* wp_init_identity_all p tu' cls Q.
  Proof.
    rewrite /wp_init_identity_all /wp_init_identity.
    iIntros (sub) "Q [X Y]".
    iDestruct (unsettledR_ok with "X") as "[X %Hs]"; eauto. iFrame.
    iIntros "X". rewrite (class_vbases_sub _ _ _ _ sub Hs).
    iDestruct ("Y" with "[X]") as "Y"; first by iApply derivationsR_ok_supports.
    iApply (vbases_identity_frame with "Q Y").
    - intros. first [ by apply (vbase_settledR_ok sub) | by apply (vbase_unsettledR_ok sub)
                    | by apply (vbase_ownR_ok sub) ].
    - intros. first [ by apply (vbase_settledR_back sub) | by apply (vbase_unsettledR_back sub)
                    | by apply (vbase_ownR_back sub) ].
  Qed.

  Lemma wp_unsettle_identity_all_frame p tu tu' cls Q Q' :
    sub_module tu tu' ->
    Q' -* Q |-- wp_unsettle_identity_all p tu cls Q' -* wp_unsettle_identity_all p tu' cls Q.
  Proof.
    rewrite /wp_unsettle_identity_all /wp_unsettle_identity.
    iIntros (sub) "Q [X Y]".
    iDestruct (derivationsR_ok with "X") as "[X %Hs]"; eauto. iFrame.
    iIntros "X". rewrite (class_vbases_sub _ _ _ _ sub Hs).
    iDestruct ("Y" with "[X]") as "Y"; first by iApply unsettledR_ok_supports.
    iApply (vbases_identity_frame with "Q Y").
    - intros. first [ by apply (vbase_settledR_ok sub) | by apply (vbase_unsettledR_ok sub)
                    | by apply (vbase_ownR_ok sub) ].
    - intros. first [ by apply (vbase_settledR_back sub) | by apply (vbase_unsettledR_back sub)
                    | by apply (vbase_ownR_back sub) ].
  Qed.

  Lemma wp_revert_identity_all_frame p tu tu' cls Q Q' :
    sub_module tu tu' ->
    Q' -* Q |-- wp_revert_identity_all p tu cls Q' -* wp_revert_identity_all p tu' cls Q.
  Proof.
    rewrite /wp_revert_identity_all /wp_revert_identity.
    iIntros (sub) "Q [X Y]".
    iDestruct (derivationsR_ok with "X") as "[X %Hs]"; eauto. iFrame.
    iIntros "X". rewrite (class_vbases_sub _ _ _ _ sub Hs).
    iDestruct ("Y" with "[X]") as "Y"; first by iApply unsettledR_ok_supports.
    iApply (vbases_identity_frame with "Q Y").
    - intros. first [ by apply (vbase_settledR_ok sub) | by apply (vbase_unsettledR_ok sub)
                    | by apply (vbase_ownR_ok sub) ].
    - intros. first [ by apply (vbase_settledR_back sub) | by apply (vbase_unsettledR_back sub)
                    | by apply (vbase_ownR_back sub) ].
  Qed.

  Lemma wp_settle_identity_all_frame p tu tu' cls Q Q' :
    sub_module tu tu' ->
    Q' -* Q |-- wp_settle_identity_all p tu cls Q' -* wp_settle_identity_all p tu' cls Q.
  Proof.
    rewrite /wp_settle_identity_all /wp_settle_identity.
    iIntros (sub) "Q [X Y]".
    iDestruct (unsettledR_ok with "X") as "[X %Hs]"; eauto. iFrame.
    iIntros "X". rewrite (class_vbases_sub _ _ _ _ sub Hs).
    iDestruct ("Y" with "[X]") as "Y"; first by iApply derivationsR_ok_supports.
    iApply (vbases_identity_frame with "Q Y").
    - intros. first [ by apply (vbase_settledR_ok sub) | by apply (vbase_unsettledR_ok sub)
                    | by apply (vbase_ownR_ok sub) ].
    - intros. first [ by apply (vbase_settledR_back sub) | by apply (vbase_unsettledR_back sub)
                    | by apply (vbase_ownR_back sub) ].
  Qed.
End with_cpp.
