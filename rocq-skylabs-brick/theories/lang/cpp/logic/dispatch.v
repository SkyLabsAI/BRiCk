(*
 * Copyright (c) 2020 BlueRock Security, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)
(**
 * reflecting virtual function dispatch in the logic.
 *)
Require Import skylabs.iris.extra.proofmode.proofmode.
Require Import skylabs.lang.cpp.syntax.
Require Import skylabs.lang.cpp.semantics.
Require Import skylabs.lang.cpp.logic.pred.
Require Import skylabs.lang.cpp.logic.heap_pred.
Require Import skylabs.lang.cpp.logic.path_pred.
Require Import skylabs.lang.cpp.logic.translation_unit.

Section with_cpp.
  Context `{Σ : cpp_logic}.

  (* [path_names ls] extracts the names from [ls], failing if any element is not
     [Tnamed n] for some [n]

     NOTE: this is effectively [traverse].
   *)
  Fixpoint path_names (ls : list type) : option (list globname) :=
    match ls with
    | nil => Some nil
    | Tnamed nm :: ls => cons nm <$> path_names ls
    | _ => None
    end.


  (** [base_to_derived derived path] is the offset to [derived]
      from the path [path]. For example,
      [[
      Eval simpl in base_to_derived "D" ["B";"A";"X"]%bs.
      (* = o_id ,, o_derived σ "X" "A" ,, o_derived σ "A" "B" ,, o_derived σ "B" "D" *)
      ]]

      NOTE the arguments are the same as [derived_to_base] but the direction
           of the cast is swapped.
   *)
  Fixpoint base_to_derived {σ : genv} (derived : globname) (path : list globname) : offset :=
    match path with
    | nil => o_id
    | base :: rest => o_dot (base_to_derived base rest) (o_derived σ base derived)
    end.

  Definition base_to_derived_ty {σ : genv} (derived : globname) (path : list type) : option offset :=
    base_to_derived derived <$> path_names path.

  Example _0 : forall {σ: genv},
      base_to_derived_ty "D" [Tnamed "C";Tnamed "B";Tnamed "A"] =
      Some (o_id ,, _derived "A" "B" ,, _derived "B" "C" ,, _derived "C" "D").
  Proof. reflexivity. Succeed Qed. Abort.

  (** [derived_to_base derived path] is the offset from [derived]
      from the path [path]. For example,
      [[
      Eval simpl in derived_to_base "::D" ["::B";"::A";"::X"]%bs.
      (* =  o_base σ "::D" "::B" ,, (o_base σ "::B" "::A" ,, (o_base σ "::A" "::X" ,, o_id)) *)
      ]]

      NOTE the arguments are the same as [base_to_derived] but the direction
           of the cast is swapped.
   *)
  Fixpoint derived_to_base {σ : genv} (derived : globname) (path : list globname) : offset :=
    match path with
    | nil => o_id
    | base :: rest => o_dot (o_base σ derived base) (derived_to_base base rest)
    end.

  Definition derived_to_base_ty {σ : genv} (derived : globname) (path : list type) : option offset :=
    derived_to_base derived <$> path_names path.

  Example _0 : forall {σ: genv},
      derived_to_base_ty "D" [Tnamed "C";Tnamed "B";Tnamed "A"] =
      Some (_base "D" "C" ,, (_base "C" "B" ,, (_base "B" "A" ,, o_id))).
  Proof. simpl. reflexivity. Succeed Qed. Abort.

  (** If successful, returns a pair of the function pointer to the
      implementation and the downcast for [this] pointer. A pure virtual
      final overrider gives [None]: the call is undefined
      ([class.abstract]/6), even if the function has a definition. *)
  Definition get_impl {σ} (base : globname) (path : list globname) (f : obj_name)
    : option (ptr * globname * offset) :=
    match dispatch.dispatch σ base path f with
    | None => None
    | Some (cls, path, fptr) =>
        if dispatch.is_pure (dispatch.class_decl σ.(genv_tu) cls) fptr then None
        else Some (_global fptr, cls, base_to_derived cls path)
    end.

  Section tu.
    Context `{σ : genv}.
    Variable tu : translation_unit.

    Definition tu_get_impl (base : globname) (path : list globname) (f : obj_name)
      : option (ptr * globname * offset) :=
      match dispatch.tu_dispatch tu base path f with
      | Some (cls, path, fptr) =>
          if dispatch.is_pure (dispatch.class_decl tu cls) fptr then None
          else Some (_global fptr, cls, base_to_derived cls path)
      | None => None
      end.

    Lemma tu_get_impl_ok (MOD : tu ⊧ σ) : forall base path fn a b c,
        tu_get_impl base path fn = Some (a, b, c) ->
        get_impl base path fn = Some (a, b, c).
    Proof.
      rewrite /tu_get_impl/get_impl => base path fn a b c.
      case E: (dispatch.tu_dispatch tu base path fn) => [[[cls p] fp]|//].
      rewrite (dispatch.tu_dispatch_ok σ tu MOD _ _ _ _ _ _ E).
      case Ed: (dispatch.class_decl tu cls) => [g|//].
      by rewrite (dispatch.class_decl_ok tu MOD _ _ Ed).
    Qed.

    Lemma resolve_match_get_impl (MOD : tu ⊧ σ) {PROP : bi} base path fn a b c (P : _ -> PROP) :
        tu_get_impl base path fn = Some (a, b, c) ->
        P (a, b, c) -|-
      match get_impl base path fn with
      | Some x => P x
      | None => False
      end.
    Proof. intros; erewrite tu_get_impl_ok; eauto. Qed.
  End tu.

  (** [vimpl_call this r Q] continues [Q] with the function and the [this]
      pointer of [r], the result of dispatch through a virtual base
      ([dispatch.vdispatch]). The overrider of [VAbove] is in a subobject of
      the [phase] object: the client gives the location of the [phase]
      object, and of its virtual base [M] if the overrider is in [M], with
      [vbase_ptr] (agent-docs/vbases-with-vtables.md, section 3, option (i)). *)
  Definition vimpl_call {σ : genv} (this : ptr) (r : option dispatch.vimpl)
      (Q : forall (faddr : ptr) (cls_type : globname) (this_addr : ptr), mpred) : mpred :=
    match r with
    | Some (dispatch.VHere c cpath fn) => Q (_global fn) c (this ,, base_to_derived c cpath)
    | Some (dispatch.VAbove phase vb rest top tpath c fn) =>
        Exists pd, vbase_ptr phase vb pd (this ,, base_to_derived vb rest) **
        (* several [phase] objects can share the virtual base [vb]; the one
           whose constructor or destructor is active, or the complete object,
           has the identity path [[phase]] *)
        ((Exists q, pd |-> derivationR phase [phase] q ** True) //\\
        match top with
        | None => Q (_global fn) c (pd ,, derived_to_base phase tpath)
        | Some m => Exists pm, vbase_ptr phase m pd pm ** Q (_global fn) c (pm ,, derived_to_base m tpath)
        end)
    | None => (* the function was not found, or the final overrider is not unique *)
        False
    end.

  Lemma vimpl_call_frame {σ : genv} this r (Q Q' : ptr -> globname -> ptr -> mpred) :
    Forall a b c, Q a b c -* Q' a b c |-- vimpl_call this r Q -* vimpl_call this r Q'.
  Proof.
    iIntros "X Y". rewrite /vimpl_call.
    case: r => [[c cpath fn|phase vb rest [m|] tpath c fn]|] //.
    - by iApply "X".
    - iDestruct "Y" as (pd) "[#V Y]". iExists pd. iFrame "V". iSplit.
      + by iDestruct "Y" as "[$ _]".
      + iDestruct "Y" as "[_ Y]". iDestruct "Y" as (pm) "[#M Y]".
        iExists pm. iFrame "M". by iApply "X".
    - iDestruct "Y" as (pd) "[#V Y]". iExists pd. iFrame "V". iSplit.
      + by iDestruct "Y" as "[$ _]".
      + iDestruct "Y" as "[_ Y]". by iApply "X".
  Qed.

  (** [resolve_virtual σ this cls f Q] returns [Q fa this'] if resolving [f] on
      [this] results in a function that is equivalent to calling the pointer [fa]
      passing [this'] as the "this" argument.

      TODO: this definition should be changed to use [tu_get_impl] above.
   *)
  Definition resolve_virtual
             {σ : genv} (this : ptr) (cls : globname) (f : obj_name)
             (Q : forall (faddr : ptr) (cls_type : globname) (this_addr : ptr), mpred)
    : mpred :=
    Exists (path : list globname), (* denoteModule (resolve:=σ) tu ** *)
      ((Exists q, this |-> derivationR cls path q ** [| path <> nil |] ** True) //\\
      match get_impl cls path f with
      | Some (fa, cls, off) => Q fa cls (_offset_ptr this off)
      | None => vimpl_call this (dispatch.vdispatch σ cls path f) Q
      end).

  (** [with_mdc this cls Q] reads, without consuming it, the path [mdc] that
      [this |-> derivationR cls mdc q] records for the [cls] object at [this],
      and continues as [Q mdc]. [mdc] is not empty: it runs from the class of
      the most-derived object to [cls]; during construction or destruction it
      starts instead at the class whose constructor or destructor runs, as
      [class.cdtor] prescribes for virtual calls, <<typeid>> and
      <<dynamic_cast>>. [resolve_virtual] reads [derivationR] the same way.
   *)
  Definition with_mdc {σ : genv} (this : ptr) (cls : globname)
      (Q : list globname -> mpred) : mpred :=
    Exists mdc : list globname,
      (Exists q, this |-> derivationR cls mdc q ** [| mdc <> nil |] ** True) //\\ Q mdc.

  Lemma with_mdc_frame {σ : genv} (this : ptr) (cls : globname) (Q Q' : list globname -> mpred) :
    Forall mdc, Q mdc -* Q' mdc |-- with_mdc this cls Q -* with_mdc this cls Q'.
  Proof.
    rewrite /with_mdc. iIntros "X Y". iDestruct "Y" as (mdc) "Y".
    iExists mdc. iSplit; first by iDestruct "Y" as "[$ _]".
    iDestruct "Y" as "[_ Y]". by iApply "X".
  Qed.

  Lemma resolve_virtual_frame {σ : genv} (cls : globname) (this : ptr) f
    (Q Q' : ptr → globname → ptr → mpredI) :
        Forall (a : ptr) (b : globname) (c : ptr), Q a b c -* Q' a b c
    |-- resolve_virtual this cls f Q -* resolve_virtual this cls f Q'.
  Proof.
    intros.
    rewrite /resolve_virtual.
    iIntros "X Y".
    iDestruct "Y" as (path) "Y".
    iExists path; iFrame.
    iSplit.
    { iDestruct "Y" as "[$ _]". }
    { iDestruct "Y" as "[_ Y]". case_match.
      - destruct p as [[??]?]. by iApply "X".
      - by iApply (vimpl_call_frame with "X"). }
  Qed.

  (** [with_complete_obj this cls K] continues as [K md pd] with the class
      [md] and the location [pd] of the most-derived object of the [cls]
      object at [this], read from its identity token as for
      <<dynamic_cast<void*>>> ([wp_operand_cast_dynamic_void]). During a
      constructor or destructor, [md] is its class ([class.cdtor]); the
      callers that destroy the complete object ask for [completeR md] at [pd],
      which a base subobject does not have. *)
  Definition with_complete_obj {σ : genv} (this : ptr) (cls : globname)
      (K : globname -> ptr -> mpred) : mpred :=
    with_mdc this cls (fun mdc =>
      match mdc with
      | md :: path =>
          match dispatch.path_shape_of σ.(genv_tu) md path with
          | Some dispatch.NvPath => K md (this ,, base_to_derived md path)
          | Some (dispatch.VbPath vb rest) =>
              Exists pd, vbase_ptr md vb pd (this ,, base_to_derived vb rest) **
              ((Exists q, pd |-> derivationR md [md] q ** True) //\\ K md pd)
          | None => False
          end
      | [] => False
      end%I).

  Lemma with_complete_obj_frame {σ : genv} this cls (K K' : globname -> ptr -> mpred) :
    Forall md pd, K md pd -* K' md pd |-- with_complete_obj this cls K -* with_complete_obj this cls K'.
  Proof.
    iIntros "X". rewrite /with_complete_obj. iApply with_mdc_frame.
    iIntros ([|md path]) "Y"; first done.
    case: (dispatch.path_shape_of _ _ _) => [[|vb rest]|] //.
    - by iApply "X".
    - iDestruct "Y" as (pd) "[#V Y]". iExists pd. iFrame "V". iSplit.
      + by iDestruct "Y" as "[$ _]".
      + iDestruct "Y" as "[_ Y]". by iApply "X".
  Qed.

  (** Dispatch through a virtual base, computed in [tu]. *)
  Lemma resolve_virtual_vbase {σ : genv} tu (MOD : tu ⊧ σ) (this : ptr) cls f path r (Q : ptr -> globname -> ptr -> mpred) :
    dispatch.tu_vdispatch tu cls path f = Some r ->
    (Exists q, this |-> derivationR cls path q ** [| path <> nil |] ** True) //\\
      vimpl_call this (Some r) Q
    |-- resolve_virtual this cls f Q.
  Proof.
    move=> /(dispatch.tu_vdispatch_ok tu MOD) Hv.
    rewrite /resolve_virtual. iIntros "H". iExists path.
    by rewrite /get_impl (dispatch.vdispatch_dispatch_None _ _ _ _ Hv) Hv.
  Qed.

End with_cpp.
