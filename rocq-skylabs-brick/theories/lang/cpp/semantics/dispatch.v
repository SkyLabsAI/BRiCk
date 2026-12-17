(*
 * Copyright (C) 2020-2022 BlueRock Security, Inc.
 *
 * SPDX-License-Identifier:AGPL-3.0-or-later
 *)
Require Import stdpp.decidable.
Require Import skylabs.lang.cpp.syntax.
Require Import skylabs.lang.cpp.semantics.genv.
Require Import skylabs.lang.cpp.semantics.subtyping.

(** Dispatching to a virtual function contains two pieces:
    1. Finding the correct function to invoke
    2. Fixing up the dispatch object.
    Consider the following example
    ```c++
    struct A { virtual void foo() = 0; };
    struct B : public A { virtual void foo() { } };

    A* a = new B();
    a->foo(); // same as [static_cast<B*>(a)->B::foo()]
    ```
    NOTE in order to dispatch to the overridden function
         the [dispatch] function also introduces a cast to
         get a pointer of the correct type.
 *)

Section dispatch.
  Context (σ : genv).

  Definition list_get {T} (t : name) (l : list (name * T)) : option T :=
    snd <$> List.find (fun '(t',_) => bool_decide (t = t')) l.

  (** [is_vdtor g f] holds when [f] is the destructor of [g], a class with
      virtual bases. Dispatch does not select such a destructor: its function
      is the destructor of a base-class subobject, which does not destroy the
      virtual bases, while a destructor call through dispatch (for example
      <<x->~X()>>) destroys the complete object, virtual bases included
      ([class.dtor]/13). *)
  Definition is_vdtor (g : option GlobDecl) (f : obj_name) : bool :=
    match g with
    | Some (Gvstruct vs) => bool_decide (f = vs.(vs_struct).(s_dtor))
    | _ => false
    end.

  (** [bottom_ok g f]: dispatch can select [f] of the class [g] at the end of
      the path. *)
  Definition bottom_ok (g : option GlobDecl) (f : obj_name) : bool :=
    match g with
    | Some (Gstruct _) => true
    | Some (Gvstruct _) => negb (is_vdtor g f)
    | _ => false
    end.

  (** [override_step g below] is the body of class [g] that overrides along a
      path whose next class (towards the base) is [below]: the class itself,
      or, for a class with virtual bases, its non-virtual part, but only if
      [below] is not one of its virtual bases. A step to a virtual base has no
      static offset, and the final overrider through it may be in a class
      that is not on the path (agent-docs/vbases-with-vtables.md, section 3):
      [vdispatch] below does dispatch through it. *)
  Definition override_step (g : GlobDecl) (below : list globname) : option Struct :=
    match g with
    | Gstruct st => Some st
    | Gvstruct vs =>
        match below with
        | b :: _ => if bool_decide (b ∈ fst <$> vs.(vs_vbases)) then None else Some vs.(vs_struct)
        | nil => None
        end
    | _ => None
    end.

  (** [dispatch path fn = Some (impl_class, impl_path, impl_fn)]
      dispatches [fn] (the name of a member function on [Tnamed base])
      given the path [path] (which is [mdc..base].
      NOTE: [path] takes the form of the [path] argument to [identity].
      NOTE: [base_to_derived impl_class impl_path] is the cast used to
            construct the new `this` pointer.
      - [impl_class] is the name of the class that is providing the implementation
      - [impl_fn] is the name of the function to call
      - [impl_path] is the path from (base..impl].
      Some examples assuming:
      ```c++
      struct A { virtual void f(); };
      struct B : public A { virtual void f(); };
      struct C : public B { };
      ```
      - [dispatch ["::C","::B","::A"] "A::f()" = Some ("::B", ["::A"], "B::f()")]
      - [dispatch ["::C","::A"] "B::f()" = Some ("::B", [], "B::f()")]
   *)
  #[local] Fixpoint dispatch (base : globname) (path : list globname) (fn : obj_name)
    : option (globname * list globname * obj_name) :=
    match path with
    | nil =>
        (* virtual dispatch is not allowed on uninitialized objects *)
        None
    | bottom :: nil =>
        (* to perform virtual dispatch, the identity must be a
           path from [base] to a most-derived-class *)
        if bool_decide (bottom = base) && bottom_ok (glob_def σ base) fn
        then Some (base, [], fn)
        else None
    | next :: rest =>
        dispatch base rest fn ≫= fun rr =>
          match glob_def σ next ≫= fun g => override_step g rest with
          | Some st =>
              let '(_, _, override) := rr in
              match list_get override st.(s_overrides) with
              | Some cand' =>
                  if is_vdtor (glob_def σ next) cand' then None else Some (next, rest, cand')
              | None => Some rr
              end
          | None => None
          end
    end.

  Section tu.
    Variable tu : translation_unit.

    #[local] Fixpoint tu_dispatch (base : globname) (path : list globname) (fn : obj_name)
      : option (globname * list globname * obj_name) :=
      match path with
      | nil =>
          (* virtual dispatch is not allowed on uninitialized objects *)
          None
      | bottom :: nil =>
          (* to perform virtual dispatch, the identity must be a
           path from [base] to a most-derived-class *)
          if bool_decide (bottom = base) && bottom_ok (tu.(types) !! base) fn
          then Some (base, [], fn)
          else None
      | next :: rest =>
          tu_dispatch base rest fn ≫= fun rr =>
            match tu.(types) !! next ≫= fun g => override_step g rest with
            | Some st =>
                let '(_, _, override) := rr in
                match list_get override st.(s_overrides) with
                | Some cand' =>
                    if is_vdtor (tu.(types) !! next) cand' then None else Some (next, rest, cand')
                | None => Some rr
                end
            | None => None
            end
      end.

    Theorem tu_dispatch_ok (MOD : tu ⊧ σ) : forall path base fn a b c,
        tu_dispatch base path fn = Some (a,b,c) -> dispatch base path fn = Some (a,b,c).
    Proof.
      induction path as [|x path IHpath]; intros base fn a b c; first done.
      destruct path as [|y path].
      { rewrite /= /glob_def. case: (bool_decide (x = base)) => //=.
        destruct (tu.(types) !! base) as [[]|] eqn:Hb => //=.
        - move: (glob_def_genv_compat_struct (Hσ:=MOD) _ Hb). rewrite /glob_def => ->. exact: id.
        - move: (glob_def_genv_compat_vstruct (Hσ:=MOD) _ Hb). rewrite /glob_def => ->. exact: id. }
      change (tu_dispatch base (x :: y :: path) fn) with
        (tu_dispatch base (y :: path) fn ≫= fun rr =>
          match tu.(types) !! x ≫= fun g => override_step g (y :: path) with
          | Some st =>
              let '(_, _, override) := rr in
              match list_get override st.(s_overrides) with
              | Some cand' =>
                  if is_vdtor (tu.(types) !! x) cand' then None else Some (x, y :: path, cand')
              | None => Some rr
              end
          | None => None
          end).
      change (dispatch base (x :: y :: path) fn) with
        (dispatch base (y :: path) fn ≫= fun rr =>
          match glob_def σ x ≫= fun g => override_step g (y :: path) with
          | Some st =>
              let '(_, _, override) := rr in
              match list_get override st.(s_overrides) with
              | Some cand' =>
                  if is_vdtor (glob_def σ x) cand' then None else Some (x, y :: path, cand')
              | None => Some rr
              end
          | None => None
          end).
      case Heq: (tu_dispatch base (y :: path) fn) => [[[a' b'] c']|//].
      rewrite (IHpath _ _ _ _ _ Heq) [Some _ ≫= _]/= [Some _ ≫= _]/=.
      rewrite /glob_def.
      destruct (tu.(types) !! x) as [[]|] eqn:Hx => //.
      - move: (glob_def_genv_compat_struct (Hσ:=MOD) _ Hx). rewrite /glob_def => ->. exact: id.
      - move: (glob_def_genv_compat_vstruct (Hσ:=MOD) _ Hx). rewrite /glob_def => ->. exact: id.
    Qed.

  End tu.

End dispatch.

(** * Paths through a virtual base, and dispatch through them

    A path of [derivationR] starts at the class [phase], whose constructor or
    destructor set the identity last, and goes down to a subobject. Its first
    step can go to a virtual base [vb] of [phase] (a path
    [phase :: vb :: rest]). All its other steps go to non-virtual bases
    (agent-docs/vbases-with-vtables.md, section "Decisions").

    The functions below read the classes from a translation unit [tu]. The
    logic uses them with the whole program, [genv_tu σ]. The [_ok] lemmas let
    a proof compute them with a smaller [tu]: a result found in [tu] is the
    result in the whole program. *)

(** [class_decl tu cls] is the declaration of the class [cls], if [cls] is a
    class with or without virtual bases. *)
Definition class_decl (tu : translation_unit) (cls : globname) : option GlobDecl :=
  match tu.(types) !! cls with
  | Some (Gstruct st) => Some (Gstruct st)
  | Some (Gvstruct vs) => Some (Gvstruct vs)
  | _ => None
  end.

Lemma class_decl_ok {σ : genv} tu (MOD : tu ⊧ σ) cls g :
  class_decl tu cls = Some g -> class_decl σ.(genv_tu) cls = Some g.
Proof.
  rewrite /class_decl. destruct (tu.(types) !! cls) as [[]|] eqn:E => //= -[<-].
  - move: (glob_def_genv_compat_struct (Hσ := MOD) _ E). rewrite /glob_def. by move=> ->.
  - move: (glob_def_genv_compat_vstruct (Hσ := MOD) _ E). rewrite /glob_def. by move=> ->.
Qed.

(** The non-virtual part of a class. *)
Definition decl_struct (g : GlobDecl) : option Struct :=
  match g with
  | Gstruct st => Some st
  | Gvstruct vs => Some vs.(vs_struct)
  | _ => None
  end.

(** All the virtual bases of a class, direct or indirect. *)
Definition decl_vbases (g : GlobDecl) : list globname :=
  match g with
  | Gvstruct vs => fst <$> vs.(vs_vbases)
  | _ => []
  end.

(** ** The shape of a path *)

(** [step_kinds tu derived path] tells, for each step of [derived :: path],
    if it goes to a virtual base ([true]). [None] if a class on the path is
    not known. *)
Fixpoint step_kinds (tu : translation_unit) (derived : globname) (path : list globname)
    : option (list bool) :=
  match path with
  | [] => Some []
  | b :: rest =>
      class_decl tu derived ≫= fun g =>
      cons (bool_decide (b ∈ decl_vbases g)) <$> step_kinds tu b rest
  end.

Variant path_shape : Set :=
| NvPath
  (** each step goes to a non-virtual base: [base_to_derived] along the path
      is a static offset. *)
| VbPath (vb : globname) (rest : list globname)
  (** the first step goes to the virtual base [vb], and the steps of
      [vb :: rest] go to non-virtual bases. *).

(** [path_shape_of tu derived path] is [None] if a class is not known, or if a
    step other than the first goes to a virtual base. *)
Definition path_shape_of (tu : translation_unit) (derived : globname) (path : list globname)
    : option path_shape :=
  step_kinds tu derived path ≫= fun ks =>
  match ks, path with
  | k :: ks', vb :: rest =>
      if forallb negb ks' then Some (if k then VbPath vb rest else NvPath) else None
  | _, _ => Some NvPath
  end.

Lemma step_kinds_ok {σ : genv} tu (MOD : tu ⊧ σ) path : forall derived ks,
  step_kinds tu derived path = Some ks -> step_kinds σ.(genv_tu) derived path = Some ks.
Proof.
  elim: path => [//|b rest IH] derived ks /=.
  case E: (class_decl tu derived) => [g|//] /=.
  rewrite (class_decl_ok _ MOD _ _ E) /=.
  case E': (step_kinds tu b rest) => [ks'|//] /=.
  by rewrite (IH _ _ E').
Qed.

Lemma path_shape_of_ok {σ : genv} tu (MOD : tu ⊧ σ) derived path sh :
  path_shape_of tu derived path = Some sh -> path_shape_of σ.(genv_tu) derived path = Some sh.
Proof.
  rewrite /path_shape_of. case E: (step_kinds tu derived path) => [ks|//] /=.
  by rewrite (step_kinds_ok _ MOD _ _ _ E).
Qed.

(** ** The classes below a class *)

Definition decl_bases (g : GlobDecl) : list globname :=
  (fst <$> from_option s_bases [] (decl_struct g)) ++ decl_vbases g.

(** [hier tu fuel cls] lists the declarations of [cls] and of all its bases,
    direct or indirect, virtual or not. [None] if a class is not known or if
    [fuel] (a bound on the height of the hierarchy) is not sufficient. *)
Fixpoint hier (tu : translation_unit) (fuel : nat) (cls : globname)
    : option (list (globname * GlobDecl)) :=
  match fuel with
  | 0 => None
  | S fuel =>
      class_decl tu cls ≫= fun g =>
      (fun hs => (cls, g) :: List.concat hs) <$> mapM (hier tu fuel) (decl_bases g)
  end.

(** More fuel, and the whole program, give the same result. *)
Lemma hier_ok {σ : genv} tu (MOD : tu ⊧ σ) fuel fuel' : forall cls hs,
  fuel <= fuel' ->
  hier tu fuel cls = Some hs -> hier σ.(genv_tu) fuel' cls = Some hs.
Proof.
  elim: fuel fuel' => [//|fuel IH] [|fuel'] cls hs Hle /=; first lia.
  case E: (class_decl tu cls) => [g|//] /=.
  rewrite (class_decl_ok _ MOD _ _ E) /=.
  case E': (mapM (hier tu fuel) (decl_bases g)) => [hss|//] /= Hhs.
  move: E' => /mapM_Some Hall.
  have -> : mapM (hier σ.(genv_tu) fuel') (decl_bases g) = Some hss.
  { apply mapM_Some. eapply Forall2_impl; [exact: Hall|] => ?? /IH. apply. lia. }
  done.
Qed.

(** ** The final overrider through a virtual base

    Dispatch through the path [phase :: vb :: rest] has two parts:
    - along [vb :: rest], as [dispatch] does: this finds the overrider [g0]
      among the classes of the path;
    - then among the subobjects of the [phase] object that contain the [vb]
      subobject: the [phase] object itself, and each subobject whose class has
      [vb] as virtual base. These are reached from the [phase] object along
      non-virtual bases, or from one of its other virtual bases [M] along
      non-virtual bases. No other subobject contains the [vb] subobject, so
      no other class can override [g0] for it ([class.virtual]/2).

    The final overrider must be unique ([class.virtual]/2): if it is not, the
    result is [None]. *)

(** A subobject of the [phase] object: from the [phase] object ([None]) or
    from its virtual base [M] ([Some M]), then along non-virtual bases. *)
Definition vloc : Set := option globname * list globname.

Section final_overrider.
  Variables (hs : list (globname * GlobDecl)) (vb : globname).

  Definition has_vb (cls : globname) : bool :=
    match list_get cls hs with
    | Some g => bool_decide (vb ∈ decl_vbases g)
    | None => false
    end.

  (** [vb_subs fuel cls]: the non-virtual paths from [cls] to its subobjects
      that contain the [vb] subobject, [[]] included. *)
  Fixpoint vb_subs (fuel : nat) (cls : globname) : option (list (list globname)) :=
    match fuel with
    | 0 => None
    | S fuel =>
        (list_get cls hs ≫= decl_struct) ≫= fun st =>
        (fun pss => [] :: List.concat pss) <$>
          mapM (fun b => if has_vb b
                         then (fun ps => cons b <$> ps) <$> vb_subs fuel b
                         else Some []) (fst <$> st.(s_bases))
    end.

  Definition loc_class (phase : globname) (l : vloc) : globname :=
    default (default phase l.1) (last l.2).

  (** [overrider_of cls n]: the function of [cls] that overrides [n]. *)
  Definition overrider_of (cls : globname) (n : obj_name) : option obj_name :=
    (list_get cls hs ≫= decl_struct) ≫= fun st => list_get n st.(s_overrides).

  (** The functions that override [names], repeated [k] times. *)
  Fixpoint override_closure (phase : globname) (subs : list vloc) (k : nat)
      (names : list obj_name) : list obj_name :=
    match k with
    | 0 => names
    | S k =>
        override_closure phase subs k (remove_dups (names ++
          omap (fun '(l, n) => overrider_of (loc_class phase l) n) (list_prod subs names)))
    end.

  Fixpoint is_prefix (a b : list globname) : bool :=
    match a, b with
    | [], _ => true
    | x :: a', y :: b' => bool_decide (x = y) && is_prefix a' b'
    | _, _ => false
    end.

  (** [contains phase l' l]: the subobject [l'] of the [phase] object
      contains the other subobject [l], along non-virtual bases or because
      [l] is in a virtual base of the class of [l']. An overrider in [l']
      hides only the candidates that [l'] contains: an overrider of the same
      function in a different subobject does not ([class.virtual]/2). *)
  Definition contains (phase : globname) (l' l : vloc) : bool :=
    bool_decide (l' <> l) &&
    ((bool_decide (l'.1 = l.1) && is_prefix l'.2 l.2) ||
     match l.1 with
     | Some m =>
         match list_get (loc_class phase l') hs with
         | Some g => bool_decide (m ∈ decl_vbases g)
         | None => false
         end
     | None => false
     end).

  (** [final_overrider phase subs g0]:
      - [Some None]: no class of [subs] overrides [g0];
      - [Some (Some (l, h))]: [h], in the subobject [l], is the unique final
        overrider;
      - [None]: there is no unique final overrider. *)
  Definition final_overrider (phase : globname) (subs : list vloc) (g0 : obj_name)
      : option (option (vloc * obj_name)) :=
    let names := override_closure phase subs (S (length subs)) [g0] in
    let cands := omap (fun l =>
      pair l <$> head (omap (overrider_of (loc_class phase l)) names)) subs in
    let finals := List.filter (fun '(l, h) =>
      forallb (fun l' => negb (contains phase l' l) ||
                         bool_decide (overrider_of (loc_class phase l') h = None)) subs) cands in
    match cands, finals with
    | [], _ => Some None
    | _, [lh] => Some (Some lh)
    | _, _ => None
    end.
End final_overrider.

(** The result of dispatch through a virtual base. *)
Variant vimpl : Set :=
| VHere (cls : globname) (path : list globname) (fn : obj_name)
  (** as [dispatch]: [fn] of the class [cls] on the path; its [this] is at
      [base_to_derived cls path] from the subobject *)
| VAbove (phase vb : globname) (rest : list globname) (top : option globname)
    (tpath : list globname) (cls : globname) (fn : obj_name)
  (** [fn] of the class [cls], in the subobject [(top, tpath)] of the [phase]
      object. The [phase] object is found from its virtual base [vb], which is
      at [base_to_derived vb rest] from the subobject. *).

(** [is_pure g f]: [f] is a pure virtual function of [g], or [g] is not a
    known class. A call that dispatches to a pure virtual function is
    undefined ([class.abstract]/6). *)
Definition is_pure (g : option GlobDecl) (f : obj_name) : bool :=
  match g ≫= decl_struct with
  | Some st => bool_decide (list_get f st.(s_virtuals) = Some None)
  | None => true
  end.


Definition vfinal (hs : list (globname * GlobDecl)) (gP : GlobDecl) (phase vb : globname)
    (rest : list globname) (r : globname * list globname * obj_name) : option vimpl :=
  let '(c, cpath, g0) := r in
  vb_subs hs vb (length hs) phase ≫= fun nvs =>
  mapM (fun M => if bool_decide (M <> vb) && has_vb hs vb M
                 then (fun ps => pair (Some M) <$> ps) <$> vb_subs hs vb (length hs) M
                 else Some []) (decl_vbases gP) ≫= fun vss =>
  let subs := (pair None <$> nvs) ++ List.concat vss in
  final_overrider hs phase subs g0 ≫= fun res =>
  match res with
  | None => if is_pure (list_get c hs) g0 then None else Some (VHere c cpath g0)
  | Some ((top, tpath), h) =>
      let cls := loc_class phase (top, tpath) in
      (* see [is_vdtor] *)
      if is_vdtor (list_get cls hs) h || is_pure (list_get cls hs) h then None
      else Some (VAbove phase vb rest top tpath cls h)
  end.

Definition vdispatch_with (tu : translation_unit)
    (disp : globname -> list globname -> obj_name -> option (globname * list globname * obj_name))
    (base : globname) (path : list globname) (fn : obj_name) : option vimpl :=
  match path with
  | phase :: vb :: rest =>
      class_decl tu phase ≫= fun gP =>
      if bool_decide (vb ∈ decl_vbases gP) then
        disp base (vb :: rest) fn ≫= fun r =>
        (* a hierarchy is not taller than the number of classes *)
        hier tu (NM.cardinal tu.(types)) phase ≫= fun hs =>
        vfinal hs gP phase vb rest r
      else None
  | _ => None
  end.

(** [vdispatch σ base path fn]: dispatch of [fn] (a function of [base]) on
    the subobject at the end of [path], when the first step of [path] goes to
    a virtual base. *)
Definition vdispatch (σ : genv) : globname -> list globname -> obj_name -> option vimpl :=
  vdispatch_with σ.(genv_tu) (dispatch σ).
Definition tu_vdispatch (tu : translation_unit) : globname -> list globname -> obj_name -> option vimpl :=
  vdispatch_with tu (tu_dispatch tu).

Lemma tu_vdispatch_ok {σ : genv} tu (MOD : tu ⊧ σ) base path fn r :
  tu_vdispatch tu base path fn = Some r -> vdispatch σ base path fn = Some r.
Proof.
  rewrite /tu_vdispatch /vdispatch.
  have Hd := tu_dispatch_ok σ tu MOD.
  move: (tu_dispatch tu) (dispatch σ) Hd => T D Hd.
  rewrite /vdispatch_with.
  case: path => [//|phase [//|vb rest]].
  have Hh := hier_ok tu MOD (NM.cardinal tu.(types)) (NM.cardinal σ.(genv_tu).(types)) phase.
  have Hle : NM.cardinal tu.(types) <= NM.cardinal σ.(genv_tu).(types).
  { apply type_table_le_cardinal, types_compat, genv_compat_submodule, MOD. }
  move: (hier tu _ phase) (hier σ.(genv_tu) _ phase) Hh => H1 H2 Hh.
  case E: (class_decl tu phase) => [gP|//] /=.
  rewrite (class_decl_ok _ MOD _ _ E) /=.
  case_bool_decide => //.
  case E1: (T base (vb :: rest) fn) => [[[a b] c]|//] /=.
  rewrite (Hd _ _ _ _ _ _ E1) /=.
  case E2: H1 => [hs|//] /=.
  by rewrite (Hh _ Hle E2).
Qed.

(** [dispatch] does not go through a virtual base. *)
Lemma vdispatch_dispatch_None {σ : genv} base path fn r :
  vdispatch σ base path fn = Some r -> dispatch σ base path fn = None.
Proof.
  rewrite /vdispatch /vdispatch_with.
  case: path => [//|phase [//|vb rest]].
  rewrite /class_decl.
  case E: (σ.(genv_tu).(types) !! phase) => [[]|] //; rewrite [_ ≫= _]/=;
    case_bool_decide => // _.
  change (dispatch σ base (phase :: vb :: rest) fn) with
    (dispatch σ base (vb :: rest) fn ≫= fun rr =>
      match glob_def σ phase ≫= fun g => override_step g (vb :: rest) with
      | Some st =>
          let '(_, _, override) := rr in
          match list_get override st.(s_overrides) with
          | Some cand' =>
              if is_vdtor (glob_def σ phase) cand' then None else Some (phase, vb :: rest, cand')
          | None => Some rr
          end
      | None => None
      end).
  rewrite /glob_def E [Some _ ≫= _]/= bool_decide_true //.
  by case: (dispatch σ base (vb :: rest) fn).
Qed.
