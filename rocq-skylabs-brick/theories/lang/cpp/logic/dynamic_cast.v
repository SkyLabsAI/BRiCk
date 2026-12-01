(*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)
(** * The result of a <<dynamic_cast>> to a class pointer or reference

    [dyncast mdc target] reads [expr.dynamic.cast]/9
    (<https://eel.is/c++draft/expr.dynamic.cast#9>) for an operand [v] of
    class type. [mdc = phase :: v_path] is the path that [derivationR]
    records for [v]: [phase] is the class of the most-derived object (during
    construction or destruction, the class whose constructor or destructor
    runs, [class.cdtor]/6), and [v_path] goes from it to [v]. Its first step
    can go to a virtual base of [phase]; the other steps go to non-virtual
    bases (see [path_shape_of]).

    The rules for <<dynamic_cast>> are in [logic/expr.v].
 *)
Require Import skylabs.iris.extra.proofmode.proofmode.
Require Import skylabs.lang.cpp.syntax.
Require Import skylabs.lang.cpp.semantics.
Require Import skylabs.lang.cpp.logic.pred.
Require Import skylabs.lang.cpp.logic.heap_pred.
Require Import skylabs.lang.cpp.logic.dispatch.

#[local] Open Scope list_scope.

(** ** The subobjects of the most-derived object

    A subobject of the [phase] object is a [vloc] (see [vdispatch]):
    - [(None, path)]: along the non-virtual bases [path] from the [phase]
      object;
    - [(Some M, path)]: along the non-virtual bases [path] from the virtual
      base [M] of [phase].

    There is one [M] subobject for each virtual base [M]
    ([class.mi]/4), and [vs_vbases] lists all virtual bases of [phase], direct
    or indirect. So each subobject has exactly one [vloc]. *)

(** The result of a cast that succeeds. *)
Variant dyncast_result : Type :=
| DcOffset (off : offset)
  (** the operand's pointer offset by [off]. The operand and the result are
      both in the non-virtual part of the [phase] object, or both in the same
      virtual base, so the offset between them is static. *)
| DcPhase (phase : globname) (src tgt : vloc)
  (** the operand is the subobject [src] of the [phase] object, and the
      result is its subobject [tgt]. They are not in the same part, so the
      result is located with [vbase_ptr] (see [dyncast_at]). *).

Section dyncast.
  Context {σ : genv}.
  (** The classes are looked up in [tu]: [dyncast] instantiates it with the
      whole program ([genv_tu σ]); [tu_dyncast_ok] relates it to smaller [tu]s
      for computation. *)
  Variable tu : translation_unit.

  (** [public_path derived path] holds when every step of the path
      [derived :: path] goes to a public direct non-virtual base
      ([s_nonpublic_bases]). [None] if a class is not known, or if a step
      does not go to a direct non-virtual base. *)
  Fixpoint public_path (derived : globname) (path : list globname) : option bool :=
    match path with
    | [] => Some true
    | base :: rest =>
        (class_decl tu derived ≫= decl_struct) ≫= fun st =>
        if bool_decide (base ∈ fst <$> st.(s_bases)) then
          andb (bool_decide (base ∉ st.(s_nonpublic_bases))) <$> public_path base rest
        else None
    end.

  (** [vbase_public cls vb]: whether the virtual base [vb] of [cls] is a
      public base of [cls] ([vs_nonpublic_vbases]). [None] if [vb] is not a
      virtual base of [cls], or if a public and a non-public path both reach
      [vb] ([vs_mixed_access_vbases]). The standard makes [vb] public in that
      case ([class.paths]/1), but the runtime of libstdc++ (libsupc++, with
      clang 22 and gcc 14) does not always agree. For
      <<struct V0 {}; struct V1 {}; struct C2 : virtual V1, virtual V0 {};
        struct C3 : private virtual V1 {};
        struct C4 : C2, private virtual V0, private C3 {};>>
      (all classes polymorphic), <<dynamic_cast<V0*>>> of the [V1] subobject
      of a complete [C4] gives a null pointer with libstdc++. [V1] and [V0]
      are public bases of [C4], and [expr.dynamic.cast]/9.2 gives the [V0]
      subobject, as libc++abi does. *)
  Definition vbase_public (cls vb : globname) : option bool :=
    class_decl tu cls ≫= fun g =>
    match g with
    | Gvstruct vs =>
        if bool_decide (vb ∈ fst <$> vs.(vs_vbases) /\ vb ∉ vs.(vs_mixed_access_vbases))
        then Some (bool_decide (vb ∉ vs.(vs_nonpublic_vbases)))
        else None
    | _ => None
    end.

  (** [base_paths fuel cls] lists the paths [path] (as in
      [derived_to_base cls path]) to every base class subobject of [cls]
      that is reached along non-virtual bases, direct or indirect. [None] if
      a class is not known or [fuel] (the height of the hierarchy) runs
      out. *)
  Fixpoint base_paths (fuel : nat) (cls : globname) : option (list (list globname)) :=
    match fuel with
    | 0 => None
    | S fuel =>
        (class_decl tu cls ≫= decl_struct) ≫= fun st =>
            (fun pss => List.concat pss) <$> mapM (fun '(base, _) =>
              (fun paths => [base] :: (cons base <$> paths)) <$> base_paths fuel base)
              st.(s_bases)
    end.

  (** [subobjects phase]: all the subobjects of a [phase] object whose
      type is a class, the [phase] object included. The number of classes
      bounds the height of the hierarchy. *)
  Definition subobjects (phase : globname) : option (list vloc) :=
    let fuel := NM.cardinal tu.(types) in
    class_decl tu phase ≫= fun g =>
    base_paths fuel phase ≫= fun nvs =>
    mapM (fun M => (fun ps => pair (Some M) <$> ([] :: ps)) <$> base_paths fuel M)
      (decl_vbases g) ≫= fun vss =>
    Some ((pair None <$> ([] :: nvs)) ++ List.concat vss).

  (** [base_of phase x v] tells if the subobject [v] of the [phase] object
      is the subobject [x] or one of its base class subobjects:
      - [Some None]: it is not;
      - [Some (Some b)]: it is, and [b] tells if it is a public one.

      [v] is a base class subobject of [x] along non-virtual bases (then
      the path from [x] to [v] is unique), or because [v] is in a virtual
      base [M] of the class of [x]. In the second case, [v] is public in [x]
      if [M] is a public base of the class of [x] (some path to [M] is
      public, [class.paths]/1) and the path from [M] to [v] is public. *)
  Definition base_of (phase : globname) (x v : vloc) : option (option bool) :=
    let cls := loc_class phase x in
    if bool_decide (x.1 = v.1) && is_prefix x.2 v.2 then
      Some <$> public_path cls (drop (length x.2) v.2)
    else
      match v.1 with
      | Some m =>
          class_decl tu cls ≫= fun g =>
          if bool_decide (m ∈ decl_vbases g) then
            vbase_public cls m ≫= fun b1 =>
            public_path m v.2 ≫= fun b2 =>
            Some (Some (b1 && b2))
          else Some None
      | None => Some None
      end.

  (** [src_loc phase v_path]: the subobject that [derivationR] names with
      the path [phase :: v_path]. *)
  Definition src_loc (phase : globname) (v_path : list globname) : option vloc :=
    path_shape_of tu phase v_path ≫= fun sh =>
    Some match sh with
         | NvPath => (None, v_path)
         | VbPath vb rest => (Some vb, rest)
         end.

  (** [bases_of cls]: [cls] and all its bases, direct or indirect, virtual
      or not. *)
  Definition bases_of (cls : globname) : option (list globname) :=
    (fun hs : list (globname * GlobDecl) => List.map fst hs) <$> hier tu (NM.cardinal tu.(types)) cls.

  (** The virtual bases of [g] that a public and a non-public path reach. *)
  Definition decl_mixed_vbases (g : GlobDecl) : list globname :=
    match g with
    | Gvstruct vs => vs.(vs_mixed_access_vbases)
    | _ => []
    end.

  (** [cast_ok src target]: [false] for the casts from a [src] subobject to
      [target] that [dyncast_loc] leaves undetermined, although the standard
      gives their result:
      - [target] is a base of [src]. cpp2v prints these casts as
        [Cderived2base] ([expr.dynamic.cast]/5), so the rules never see
        them.
      - [src] is a base of [target] through a virtual base [V] of [target]
        that is not [src], and both a public and a non-public path reach [V]
        from [target] ([vs_mixed_access_vbases]). With a cast from [src] to
        a class derived from [src], the compiler gives the runtime a hint
        about the place of [src] in [target]. Clang (22) does not compute
        the hint correctly in this case: its search of the paths to [src]
        does not go into a virtual base a second time, so it does not see
        the public path through [V] if it finds a non-public path to [V]
        first. For
        <<struct B {}; struct V : B {}; struct L : private virtual V {};
          struct D : L, virtual V {};>>
        (all classes polymorphic) clang gives a hint that [B] is not a
        public base of [D]. Then <<dynamic_cast<D*>>> of the [B] subobject of
        a complete [D] gives a null pointer, while gcc gives the [D] object,
        as [expr.dynamic.cast]/9.1 requires.

        If all the paths from [target] to each such [V] have the same
        access, the paths that clang does not see do not change its
        hint: when a public path through [V] exists, clang also finds one
        that goes through [V]. *)
  Definition cast_ok (src target : globname) : option bool :=
    bases_of src ≫= fun sbs =>
    bases_of target ≫= fun tbs =>
    class_decl tu target ≫= fun gt =>
    if bool_decide (target <> src /\ target ∈ sbs) then Some false
    else if bool_decide (src <> target /\ src ∈ tbs) then
      mapM (fun V => if bool_decide (V = src \/ V ∉ decl_mixed_vbases gt) then Some true
                     else (fun bs => bool_decide (src ∉ bs)) <$> bases_of V)
        (decl_vbases gt) ≫= fun oks =>
      Some (forallb id oks)
    else Some true.

  (** The result for the subobject [x] from the operand [v]. *)
  Definition dyncast_result_of (phase : globname) (v x : vloc) : dyncast_result :=
    if bool_decide (x.1 = v.1) then
      if is_prefix x.2 v.2
      then DcOffset (base_to_derived (loc_class phase x) (drop (length x.2) v.2))
      else
        let root := default phase v.1 in
        DcOffset (base_to_derived root v.2 ,, derived_to_base root x.2)
    else DcPhase phase v x.

  (** [dyncast_loc mdc target] finds the subobjects of the cast:
      - [Some (Some (v, x))]: the cast succeeds; [v] is the operand and [x]
        the result, both subobjects of the [phase] object;
      - [Some None]: the cast fails (null pointer, or <<std::bad_cast>>);
      - [None]: undetermined (unknown class, [mdc = []], a path that
        [path_shape_of] rejects, or a cast that [cast_ok] rejects).

      [expr.dynamic.cast]/9.1: [v] is a public base class subobject of a
      [target] object, and only one [target] object is derived from [v].
      /9.2: [v] is a public base class subobject of the most-derived object,
      which has exactly one base class subobject of class [target], and it is
      public. /9.3: otherwise the cast fails. The [phase] object is the
      most-derived object.

      A [target] subobject can be reached through several paths of non-virtual
      bases, or through a virtual and a non-virtual path. Each such
      subobject is a separate element of [subobjects], so the cast is
      ambiguous and fails. *)
  Definition dyncast_loc (mdc : list globname) (target : globname)
      : option (option (vloc * vloc)) :=
    match mdc with
    | [] => None
    | phase :: v_path =>
        src_loc phase v_path ≫= fun v =>
        cast_ok (loc_class phase v) target ≫= fun ok =>
        if negb ok then None else
        subobjects phase ≫= fun subs =>
        let cs := List.filter (fun x => bool_decide (loc_class phase x = target)) subs in
        mapM (fun x => pair x <$> base_of phase x v) cs ≫= fun rs =>
        match omap (fun '(x, r) => pair x <$> r) rs with
        | [(x, true)] => Some (Some (v, x))
        | _ =>
            match cs with
            | [x] =>
                base_of phase (None, []) v ≫= fun v_public =>
                base_of phase (None, []) x ≫= fun x_public =>
                Some (if bool_decide (v_public = Some true /\ x_public = Some true)
                      then Some (v, x)
                      else None)
            | _ => Some None
            end
        end
    end.

  (** [dyncast_in mdc target]: as [dyncast_loc], with the result as a
      [dyncast_result]. *)
  Definition dyncast_in (mdc : list globname) (target : globname)
      : option (option dyncast_result) :=
    match mdc with
    | [] => None
    | phase :: _ =>
        dyncast_loc mdc target ≫= fun r =>
        Some (match r with
              | Some (v, x) => Some (dyncast_result_of phase v x)
              | None => None
              end)
    end.
End dyncast.

(** [dyncast] is [dyncast_in] on the whole program. *)
Definition dyncast {σ : genv} : list globname -> globname -> option (option dyncast_result) :=
  dyncast_in σ.(genv_tu).

(** ** Computing [dyncast] from a translation unit *)
Section tu_dyncast.
  Context {σ : genv} (tu : translation_unit) (MOD : tu ⊧ σ).
  #[local] Set Default Proof Using "MOD".

  #[local] Lemma mapM_mono {A B} (f g : A -> option B) (l : list A) (r : list B) :
    (forall x y, f x = Some y -> g x = Some y) -> mapM f l = Some r -> mapM g l = Some r.
  Proof using.
    move=> Hfg. elim: l r => [|a l IH] r /=; first done.
    case Ha: (f a) => [b|//] /=. rewrite (Hfg _ _ Ha) /=.
    case Hl: (mapM f l) => [bs|//] /= [<-]. by rewrite (IH _ Hl).
  Qed.

  #[local] Lemma class_struct_ok cls st :
    (class_decl tu cls ≫= decl_struct) = Some st ->
    (class_decl σ.(genv_tu) cls ≫= decl_struct) = Some st.
  Proof.
    case E: (class_decl tu cls) => [g|//] /=. by rewrite (class_decl_ok tu MOD _ _ E).
  Qed.

  #[local] Lemma public_path_ok derived path b :
    public_path tu derived path = Some b -> public_path σ.(genv_tu) derived path = Some b.
  Proof.
    elim: path derived b => [//|base rest IH] derived b /=.
    case Hd: (class_decl tu derived ≫= decl_struct) => [st|//].
    rewrite (class_struct_ok _ _ Hd) /=.
    case_bool_decide => //.
    case Hr: (public_path tu base rest) => [b'|] //= [<-].
    by rewrite (IH _ _ Hr).
  Qed.

  #[local] Lemma vbase_public_ok cls vb b :
    vbase_public tu cls vb = Some b -> vbase_public σ.(genv_tu) cls vb = Some b.
  Proof.
    rewrite /vbase_public. case E: (class_decl tu cls) => [g|//] /=.
    by rewrite (class_decl_ok tu MOD _ _ E).
  Qed.

  #[local] Lemma base_paths_ok fuel fuel' cls paths :
    fuel <= fuel' ->
    base_paths tu fuel cls = Some paths -> base_paths σ.(genv_tu) fuel' cls = Some paths.
  Proof.
    elim: fuel fuel' cls paths => [//|fuel IH] [|fuel'] cls paths /= Hle; first lia.
    case Hd: (class_decl tu cls ≫= decl_struct) => [st|//].
    rewrite (class_struct_ok _ _ Hd) /=.
    case Hm: (mapM _ _) => [pss|] //= [<-].
    erewrite mapM_mono; [done| |exact: Hm].
    move=> [base li] ps /=. case Hb: (base_paths tu fuel base) => [ps'|] //= [<-].
    by rewrite (IH fuel' base ps' ltac:(lia) Hb).
  Qed.

  #[local] Lemma cardinal_le :
    NM.cardinal tu.(types) <= NM.cardinal σ.(genv_tu).(types).
  Proof. apply type_table_le_cardinal, types_compat, genv_compat_submodule, MOD. Qed.

  #[local] Lemma subobjects_ok phase subs :
    subobjects tu phase = Some subs -> subobjects σ.(genv_tu) phase = Some subs.
  Proof.
    rewrite /subobjects. have Hle := cardinal_le.
    case E: (class_decl tu phase) => [g|//] /=. rewrite (class_decl_ok tu MOD _ _ E) /=.
    case E1: (base_paths tu _ phase) => [nvs|//] /=.
    rewrite (base_paths_ok _ _ _ _ Hle E1) /=.
    case E2: (mapM _ _) => [vss|//] /=.
    erewrite mapM_mono; [done| |exact: E2].
    move=> M ps /=. case E3: (base_paths tu _ M) => [ps'|] //= [<-].
    by rewrite (base_paths_ok _ _ _ _ Hle E3).
  Qed.

  #[local] Lemma base_of_ok phase x v r :
    base_of tu phase x v = Some r -> base_of σ.(genv_tu) phase x v = Some r.
  Proof.
    rewrite /base_of. case: (_ && _).
    - case E: (public_path tu _ _) => [b|//] /= [<-]. by rewrite (public_path_ok _ _ _ E).
    - case: v.1 => [m|//].
      case E: (class_decl tu _) => [g|//] /=. rewrite (class_decl_ok tu MOD _ _ E) /=.
      case_bool_decide => //.
      case E1: (vbase_public tu _ _) => [b1|//] /=. rewrite (vbase_public_ok _ _ _ E1) /=.
      case E2: (public_path tu _ _) => [b2|//] /=. by rewrite (public_path_ok _ _ _ E2).
  Qed.

  #[local] Lemma bases_of_ok cls bs :
    bases_of tu cls = Some bs -> bases_of σ.(genv_tu) cls = Some bs.
  Proof.
    rewrite /bases_of. case E: (hier tu _ cls) => [hs|//] /= [<-].
    by rewrite (hier_ok tu MOD _ _ _ _ cardinal_le E).
  Qed.

  #[local] Lemma cast_ok_ok src target b :
    cast_ok tu src target = Some b -> cast_ok σ.(genv_tu) src target = Some b.
  Proof.
    rewrite /cast_ok.
    case E1: (bases_of tu src) => [sbs|//] /=. rewrite (bases_of_ok _ _ E1) /=.
    case E2: (bases_of tu target) => [tbs|//] /=. rewrite (bases_of_ok _ _ E2) /=.
    case E3: (class_decl tu target) => [gt|//] /=. rewrite (class_decl_ok tu MOD _ _ E3) /=.
    case_bool_decide => //. case_bool_decide => //.
    case E4: (mapM _ _) => [oks|//] /=.
    erewrite mapM_mono; [done| |exact: E4].
    move=> V ok /=. case_bool_decide => //.
    case E5: (bases_of tu V) => [bs|//] /= [<-]. by rewrite (bases_of_ok _ _ E5).
  Qed.

  #[local] Lemma src_loc_ok phase v_path v :
    src_loc tu phase v_path = Some v -> src_loc σ.(genv_tu) phase v_path = Some v.
  Proof.
    rewrite /src_loc. case E: (path_shape_of tu _ _) => [sh|//] /=.
    by rewrite (path_shape_of_ok tu MOD _ _ _ E).
  Qed.

  Lemma tu_dyncast_loc_ok mdc target r :
    dyncast_loc tu mdc target = Some r -> dyncast_loc σ.(genv_tu) mdc target = Some r.
  Proof.
    rewrite /dyncast_loc. case: mdc => [//|phase v_path].
    case E: (src_loc tu phase v_path) => [v|//] /=. rewrite (src_loc_ok _ _ _ E) /=.
    case E0: (cast_ok tu _ _) => [ok|//] /=. rewrite (cast_ok_ok _ _ _ E0) /=.
    case: ok {E0} => //=.
    case E1: (subobjects tu phase) => [subs|//] /=. rewrite (subobjects_ok _ _ E1) /=.
    case E2: (mapM _ _) => [rs|//] /=.
    erewrite mapM_mono; last exact: E2; last first.
    { move=> x y /=. case E3: (base_of tu _ _ _) => [b|//] /= [<-].
      by rewrite (base_of_ok _ _ _ _ E3). }
    rewrite /=. case: (omap _ rs) => [|[x [|]] [|??]] //;
      case: (List.filter _ subs) => [|x' [|??]] //=;
      (case E4: (base_of tu _ _ v) => [b|//] /=; rewrite (base_of_ok _ _ _ _ E4) /=;
       case E5: (base_of tu _ _ x') => [b'|//] /=; by rewrite (base_of_ok _ _ _ _ E5)).
  Qed.

  Lemma tu_dyncast_ok mdc target r :
    dyncast_in tu mdc target = Some r -> dyncast mdc target = Some r.
  Proof.
    rewrite /dyncast /dyncast_in. case: mdc => [//|phase v_path].
    case E: (dyncast_loc tu _ _) => [l|//]. by rewrite (tu_dyncast_loc_ok _ _ _ E).
  Qed.
End tu_dyncast.

(** ** The result pointer *)

(** [dyncast_at p r K] continues as [K] with the pointer to the result [r]
    of a <<dynamic_cast>> of the operand [p].

    For [DcPhase phase src tgt], the [phase] object [pd] is found from the
    operand:
    - if [src] is in the non-virtual part of [pd], at a static offset;
    - if [src] is in the virtual base [vb] of [pd], the client gives [pd] with
      [vbase_ptr phase vb pd _]. Several [phase] objects can share the
      virtual base [vb]; as in [vimpl_call], the client shows that [pd] is
      the one with the path [[phase]].

    The result is the subobject [tgt] of [pd]: at a static offset from [pd],
    or in a virtual base [M] of [pd], which the client gives with
    [vbase_ptr phase M pd _]. *)
Section dyncast_at.
  Context `{Σ : cpp_logic} {σ : genv}.

  Definition dyncast_tgt (phase : globname) (pd : ptr) (tgt : vloc) (K : ptr -> mpred) : mpred :=
    match tgt with
    | (None, path) => K (pd ,, derived_to_base phase path)
    | (Some m, path) => Exists pm, vbase_ptr phase m pd pm ** K (pm ,, derived_to_base m path)
    end.

  Definition dyncast_at (p : ptr) (r : dyncast_result) (K : ptr -> mpred) : mpred :=
    match r with
    | DcOffset off => K (p ,, off)
    | DcPhase phase (None, path) tgt =>
        dyncast_tgt phase (p ,, base_to_derived phase path) tgt K
    | DcPhase phase (Some vb, rest) tgt =>
        Exists pd, vbase_ptr phase vb pd (p ,, base_to_derived vb rest) **
          ((Exists q, pd |-> derivationR phase [phase] q ** True) //\\
           dyncast_tgt phase pd tgt K)
    end.

  Lemma dyncast_tgt_frame phase pd tgt (K K' : ptr -> mpred) :
    Forall r, K r -* K' r |-- dyncast_tgt phase pd tgt K -* dyncast_tgt phase pd tgt K'.
  Proof.
    iIntros "X Y". case: tgt => [[m|] path] /=; last by iApply "X".
    iDestruct "Y" as (pm) "[#M Y]". iExists pm. iFrame "M". by iApply "X".
  Qed.

  Lemma dyncast_at_frame p r (K K' : ptr -> mpred) :
    Forall r, K r -* K' r |-- dyncast_at p r K -* dyncast_at p r K'.
  Proof.
    iIntros "X Y". case: r => [off|phase [[vb|] path] tgt] /=.
    - by iApply "X".
    - iDestruct "Y" as (pd) "[#V Y]". iExists pd. iFrame "V". iSplit.
      + by iDestruct "Y" as "[$ _]".
      + iDestruct "Y" as "[_ Y]". by iApply (dyncast_tgt_frame with "X Y").
    - by iApply (dyncast_tgt_frame with "X Y").
  Qed.
End dyncast_at.
