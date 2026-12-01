(*
 * Copyright (C) 2020 BlueRock Security, Inc.
 *
 * SPDX-License-Identifier:AGPL-3.0-or-later
 *)

(*
 * This file defines various class relationships that are used in C++,
 * mostly around sub-typing and virtual dispatch.
 *
 * todo: this should build on Tahina's work
 *   http://gallium.inria.fr/~tramanan/cpp/thesis/thesis.pdf
 *)
Require Import stdpp.fin_maps.
Require Import skylabs.lang.cpp.syntax.
Require Import skylabs.lang.cpp.semantics.genv.

Section extends.
  Context {σ : genv}.

  (** [class_derives σ derived path]
      - [derived] is the derived class name
      - [path] is the path from the derived class (head of the list)
        to the base class (end of the list)
      An example,
      ```c++
      class A {};
      class B : public A {};
      class C : public B {};
      ```
      the following hold:
      - [class_derives "::A" []], [class_derives "::B" []], [class_derives "::C" []]
      - [class_derives "::B" ["::A"]], [class_derives "::C" ["::B"]]
      - [class_derives "::C" ["::B","::A"]]
   *)
  Inductive class_derives (derived : name) : forall (path : list name), Prop :=
  | Derives_here {st}
      {_ : σ.(genv_tu).(types) !! derived = Some (Gstruct st)}
    : class_derives derived []

  | Derives_base base st li rest
      {_ : σ.(genv_tu).(types) !! derived = Some (Gstruct st)}
      {_ : (base, li) ∈ st.(s_bases)}
      (_ : class_derives base rest)
    : class_derives derived (base :: rest)

  (** A class with virtual bases derives from its non-virtual bases, at
      static offsets ([vs_struct]). A virtual base is not at a static
      offset, so it is not a step of a path. *)
  | Derives_here_v {vs}
      {_ : σ.(genv_tu).(types) !! derived = Some (Gvstruct vs)}
    : class_derives derived []

  | Derives_base_v base vs li rest
      {_ : σ.(genv_tu).(types) !! derived = Some (Gvstruct vs)}
      {_ : (base, li) ∈ vs.(vs_struct).(s_bases)}
      (_ : class_derives base rest)
    : class_derives derived (base :: rest)
  .

  (** [class_derives] is closed under prefixes. *)
  #[local]
  Lemma class_derives_drop path1 path2 : forall derived,
    class_derives derived (path1 ++ path2) ->
    class_derives derived path1.
  Proof.
    induction path1 => /= ? H.
    { inversion H; subst; [eapply Derives_here|eapply Derives_here|
                            eapply Derives_here_v|eapply Derives_here_v]; eauto. }
    { inversion H; subst; [eapply Derives_base|eapply Derives_base_v]; eauto. }
  Qed.

End extends.

(** The following instance enables TC resolution to prove
[class_derives σ derived base] when the translation unit [tu] and
class names [derived], [base] are ground.
*)
Existing Class class_derives.
#[global] Hint Mode class_derives - + + : typeclass_instances.

Section tu.
  Variable tu : translation_unit.

  (** The non-virtual part of a class: its body, or the [vs_struct] of a
      class with virtual bases. *)
  Definition nv_struct_of (g : GlobDecl) : option Struct :=
    match g with
    | Gstruct st => Some st
    | Gvstruct vs => Some vs.(vs_struct)
    | _ => None
    end.

  Fixpoint tu_class_derives (derived : name) (path : list name) : bool :=
    match tu.(types) !! derived ≫= nv_struct_of with
    | Some st =>
        match path with
        | nil => true
        | base :: rest =>
            if bool_decide (base ∈ (fst <$> st.(s_bases))) then
              tu_class_derives base rest
            else false
        end
    | None => false
    end.

  Context {σ : genv} {M : tu ⊧ σ}.
  Theorem tu_class_derives_sound : forall path derived,
      tu_class_derives derived path -> class_derives derived path.
  Proof using M.
    induction path =>///= derived.
    { destruct (tu.(types) !! derived) as [[]|] eqn:E => //= _.
      - revert E => /glob_def_genv_compat_struct ?. by eapply Derives_here.
      - revert E => /glob_def_genv_compat_vstruct ?. by eapply Derives_here_v. }
    { destruct (tu.(types) !! derived) as [[]|] eqn:E => //=;
        case_bool_decide as Helem => // Hrest;
        eapply list_elem_of_fmap_1 in Helem;
        destruct Helem as [[??][??]]; simplify_eq.
      - revert E => /glob_def_genv_compat_struct ?.
        eapply Derives_base; try eassumption. by apply IHpath.
      - revert E => /glob_def_genv_compat_vstruct ?.
        eapply Derives_base_v; try eassumption. by apply IHpath. }
  Qed.
End tu.

#[global] Hint Extern 0 (class_derives _ _) =>
  eapply tu_class_derives_sound; [ eassumption | vm_compute; exact I ] : typeclass_instances.

(** [class_vbases tu cls] are all the virtual bases of [cls], direct or
    indirect. *)
Definition class_vbases (tu : translation_unit) (cls : globname) : list globname :=
  match tu.(types) !! cls with
  | Some (Gvstruct vs) => fst <$> vs.(vs_vbases)
  | _ => []
  end.
