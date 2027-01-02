(*
 * Copyright (c) 2020-2024 BlueRock Security, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)
Require Import skylabs.prelude.base.
Require Export skylabs.lang.cpp.syntax.
Require Export skylabs.lang.cpp.semantics.sub_module.

(** <<__STDCPP_DEFAULT_NEW_ALIGNMENT__>> of the ABI [info]
    (<https://eel.is/c++draft/cpp.predefined#1.8>). The value depends on the
    target and on <<-fnew-alignment>>. For example, Clang uses 16 on x86-64
    and 8 on i386. Use the ABI of a concrete translation unit
    ([tu.(abi)]), or the [info] of a [GenvAbi σ info] premise: then the value
    computes. *)
Definition STDCPP_DEFAULT_NEW_ALIGNMENT (info : abi.t) : N :=
  info.(abi.new_alignment).

(** [N_is_power_of_two n] decides if [n] is a power of two. [simpl] reduces it
    for a numeral [n]: unlike [N.modulo] and [N.pow], it is not [simpl never]. *)
Fixpoint pos_is_power_of_two (p : positive) : bool :=
  match p with
  | xH => true
  | xO p => pos_is_power_of_two p
  | xI _ => false
  end.
Definition N_is_power_of_two (n : N) : bool :=
  match n with
  | N0 => false
  | Npos p => pos_is_power_of_two p
  end.

Lemma N_is_power_of_two_spec n :
  N_is_power_of_two n = true -> exists m, n = (2 ^ m)%N.
Proof.
  case: n => [//|p] /=.
  elim: p => [p _ //=|p IH /= /IH [m Hm]|_]; last by exists 0%N.
  exists (N.succ m). by rewrite N.pow_succ_r' -Hm.
Qed.

(**
A [genv] describes the dynamic semantics of a potentially incomplete program,
comprising one or more C++ translation units.
Most proofs only quantify over a single `σ : genv`, representing the complete
program being verified.

The interface includes:
- an injection of C++ translation units to genvs (which represents compilation).
- and a composition of [genv]s (which represents linking).

Today, we compose [genv]s by composing [translation_unit]s, but this is an
implementation detail that might change (see FM-2738).

A [genv] contains the result of linking translation units, plus any additional
information supplied by compiler/linker/loader/...

A value of type [translation_unit] names a concrete source translation unit and
can reduce accordingly. A value [σ : genv] instead names the linked program
environment. To keep verification modular, proofs abstract over [σ : genv] and
assume compatibility with the concrete translation units being verified, rather
than reducing through the linked program representation directly.

If we add support for dynamic linking, additional [genv]s might be involved.

If we want to do things like word-size agnostic verification, then
information about sizes etc. would need to move in here as well.

TODO: seal this?
*)
Record genv : Type :=
{ genv_tu : translation_unit
  (* ^ Implementation detail: the result of merging all the [translation_unit]s
  in the program. Might be replaced when fixing FM-2738. *)
}.

Existing Class genv.
Definition genv_abi (g : genv) : abi.t :=
  g.(genv_tu).(abi).
Definition pointer_size_bitsize (g : genv) : bitsize :=
  abi.pointer_size_bitsize (genv_abi g).
Definition char_signed (g : genv) : signed :=
  (genv_abi g).(abi.char_signed).
Definition wchar_signed (g : genv) : signed :=
  (genv_abi g).(abi.wchar_signed).
Definition genv_byte_order (g : genv) : endian :=
  (genv_abi g).(abi.byte_order).
Definition pointer_size (g : genv) := bitsize.bytesN (pointer_size_bitsize g).
(** The size of a pointer to a member of type [ty]. It is different for data
    members and for member functions: see [abi.member_pointer_bitsize]. *)
Definition member_pointer_bitsize (g : genv) (ty : type) : option bitsize :=
  abi.member_pointer_bitsize (genv_abi g) ty.
Definition member_pointer_size (g : genv) (ty : type) : option N :=
  bitsize.bytesN <$> member_pointer_bitsize g ty.
Definition genv_type_table (g : genv) : type_table :=
  g.(genv_tu).(types).

Definition signedness_of_char (σ : genv) (ct : char_type) : signed :=
  abi.signedness_of_char (genv_abi σ) ct.

(** [equivalent_int_type g ct] is the integral type that is equivalent
    (in rank and signedness) of [ct].
 *)
Definition equivalent_int_type (g : genv) (ct : char_type) : integral_type.t :=
  abi.equivalent_int_type (genv_abi g) ct.

(** * global environments *)

(** [genv_leq a b] states that [b] is an extension of [a] *)
Record genv_leq {l r : genv} : Prop :=
{ tu_le : sub_module l.(genv_tu) r.(genv_tu)
}.
Arguments genv_leq _ _ : clear implicits.

#[global] Instance PreOrder_genv_leq : PreOrder genv_leq.
Proof.
  constructor.
  { constructor; auto; reflexivity. }
  { red. destruct 1; destruct 1; constructor; etransitivity; eauto. }
Qed.
#[global] Instance: RewriteRelation genv_leq := {}.

Definition genv_eq (l r : genv) : Prop :=
  genv_leq l r /\ genv_leq r l.

#[global] Instance genv_tu_proper : Proper (genv_leq ==> sub_module) genv_tu.
Proof. solve_proper. Qed.
#[global] Instance genv_tu_flip_proper : Proper (flip genv_leq ==> flip sub_module) genv_tu.
Proof. solve_proper. Qed.

(* Sadly, neither instance is picked up by [f_equiv]. *)
#[global] Instance genv_abi_proper : Proper (genv_leq ==> eq) genv_abi.
Proof. intros ?? []. rewrite /genv_abi. by apply abi_compat. Qed.
#[global] Instance genv_abi_flip_proper : Proper (flip genv_leq ==> eq) genv_abi.
Proof. intros ?? []. rewrite /genv_abi. by symmetry; apply abi_compat. Qed.
#[global] Instance pointer_size_bitsize_proper : Proper (genv_leq ==> eq) pointer_size_bitsize.
Proof. intros ?? Hle. by rewrite /pointer_size_bitsize (genv_abi_proper _ _ Hle). Qed.
#[global] Instance pointer_size_bitsize_flip_proper : Proper (flip genv_leq ==> eq) pointer_size_bitsize.
Proof. intros ?? Hle. by rewrite /pointer_size_bitsize (genv_abi_flip_proper _ _ Hle). Qed.
#[global] Instance pointer_size_proper : Proper (genv_leq ==> eq) pointer_size.
Proof. unfold pointer_size; intros ???. f_equiv. exact: pointer_size_bitsize_proper. Qed.
#[global] Instance pointer_size_flip_proper : Proper (flip genv_leq ==> eq) pointer_size.
Proof. unfold pointer_size; intros ???. f_equiv. exact: pointer_size_bitsize_flip_proper. Qed.

#[global] Instance member_pointer_bitsize_proper :
  Proper (genv_leq ==> eq ==> eq) member_pointer_bitsize.
Proof. intros ?? Hle ?? ->. by rewrite /member_pointer_bitsize (genv_abi_proper _ _ Hle). Qed.
#[global] Instance member_pointer_bitsize_flip_proper :
  Proper (flip genv_leq ==> eq ==> eq) member_pointer_bitsize.
Proof. intros ?? Hle ?? ->. by rewrite /member_pointer_bitsize (genv_abi_flip_proper _ _ Hle). Qed.
#[global] Instance member_pointer_size_proper :
  Proper (genv_leq ==> eq ==> eq) member_pointer_size.
Proof. intros ?? Hle ?? ->. by rewrite /member_pointer_size /member_pointer_bitsize (genv_abi_proper _ _ Hle). Qed.
#[global] Instance member_pointer_size_flip_proper :
  Proper (flip genv_leq ==> eq ==> eq) member_pointer_size.
Proof. intros ?? Hle ?? ->. by rewrite /member_pointer_size /member_pointer_bitsize (genv_abi_flip_proper _ _ Hle). Qed.

#[global] Instance genv_byte_order_proper : Proper (genv_leq ==> eq) genv_byte_order.
Proof. intros ?? Hle. by rewrite /genv_byte_order (genv_abi_proper _ _ Hle). Qed.
#[global] Instance genv_byte_order_flip_proper : Proper (flip genv_leq ==> eq) genv_byte_order.
Proof. intros ?? Hle. by rewrite /genv_byte_order (genv_abi_flip_proper _ _ Hle). Qed.
(* this states that the [genv] is compatible with the given [translation_unit]
 * it essentially means that the [genv] records all the types from the
 * compilation unit and that the [genv] contains addresses for all globals
 * defined in the [translation_unit]
 *)
Class genv_compat {tu : translation_unit} {g : genv} : Prop :=
{ tu_compat : sub_module tu g.(genv_tu) }.
Arguments genv_compat _ _ : clear implicits.
Infix "⊧" := genv_compat (at level 1).

Theorem genv_byte_order_tu tu g :
    tu ⊧ g ->
    genv_byte_order g = byte_order tu.
Proof. intros. apply byte_order_flip_proper, tu_compat. Qed.

(** The ABI of [g] is the ABI of each translation unit in [g]. Use this
    lemma to compute sizes from a concrete translation unit. *)
Theorem genv_abi_tu tu g :
    tu ⊧ g ->
    genv_abi g = abi tu.
Proof. intros [H]. rewrite /genv_abi. symmetry. exact: abi_compat. Qed.

(** ** The ABI of a [genv] as a closed record

Statements of lemmas and hints do not mention [genv_abi σ]: sizes that depend
on [genv_abi σ] do not compute for an abstract [σ]. They take a premise
[GenvAbi σ info] and use [info].

The only ways to prove [GenvAbi σ info] are:

- a fact [H : tu ⊧ σ] in the context. The hint [solve_GenvAbi] sets [info]
  to the [lazy] normal form of [abi tu]. This reduction is call-by-need: it
  unfolds [tu] to its record constructor, takes the field [abi], and
  normalizes only that field. Thus the cost does not depend on the size of
  [tu]. The kernel checks the proof term with the conversion [abi tu ≡ info],
  with the same reduction.
- an assumption [GenvAbi σ info] in the context.

[GenvAbi] adds no assumption: [GenvAbi_tu] is a proved equality. *)
(* A record, not a definitional class: a solver for equalities must not
   prove [GenvAbi σ ?info] by reflexivity. *)
Class GenvAbi (σ : genv) (info : abi.t) : Prop :=
  { genv_abi_eq : genv_abi σ = info }.
#[global] Hint Mode GenvAbi + - : typeclass_instances.

Lemma GenvAbi_tu tu σ : tu ⊧ σ -> GenvAbi σ tu.(translation_unit.abi).
Proof. constructor. exact: genv_abi_tu. Qed.

(** Use [rewrite -(GenvAbi_eq HA)] to replace [info] by [genv_abi σ] in the
    proof of a lemma. *)
Lemma GenvAbi_eq {σ info} : GenvAbi σ info -> genv_abi σ = info.
Proof. by case. Qed.

(** [solve_GenvAbi] proves [GenvAbi σ ?info] from a fact [tu ⊧ σ] in the
    context. *)
Ltac solve_GenvAbi :=
  lazymatch goal with
  | |- GenvAbi ?σ ?i =>
      lazymatch goal with
      | H : ?tu ⊧ σ |- _ =>
          let info := eval lazy in tu.(translation_unit.abi) in
          unify i info;
          (* The kernel checks [abi tu ≡ info] with a head reduction of
             [abi tu]. *)
          exact_no_check (GenvAbi_tu tu σ H)
      end
  end.
#[global] Hint Extern 0 (GenvAbi _ _) => solve_GenvAbi : typeclass_instances.

(** [GenvAbiFor σ sz info] is [GenvAbi σ info] for statements about values
    of rank [sz]. The size of a rank other than [long] is the same on all
    ABIs. Thus for such a rank, [info] is [genv_abi σ], the sizes compute by
    [simpl], and the search does not look for a fact [tu ⊧ σ]: a proof about
    [int] does not depend on such a fact. *)
(* A record, not a definitional class: unification must not unfold it and
   ignore [sz]. *)
Class GenvAbiFor (σ : genv) (sz : int_rank) (info : abi.t) : Prop :=
  { genv_abi_for : GenvAbi σ info }.
#[global] Hint Mode GenvAbiFor + + - : typeclass_instances.

#[global] Instance GenvAbiFor_char σ : GenvAbiFor σ int_rank.Ichar (genv_abi σ) | 0.
Proof. by repeat constructor. Qed.
#[global] Instance GenvAbiFor_short σ : GenvAbiFor σ int_rank.Ishort (genv_abi σ) | 0.
Proof. by repeat constructor. Qed.
#[global] Instance GenvAbiFor_int σ : GenvAbiFor σ int_rank.Iint (genv_abi σ) | 0.
Proof. by repeat constructor. Qed.
#[global] Instance GenvAbiFor_longlong σ : GenvAbiFor σ int_rank.Ilonglong (genv_abi σ) | 0.
Proof. by repeat constructor. Qed.
#[global] Instance GenvAbiFor_128 σ : GenvAbiFor σ int_rank.I128 (genv_abi σ) | 0.
Proof. by repeat constructor. Qed.
(** For [long] and for a rank that is not known, use [GenvAbi]. *)
#[global] Instance GenvAbiFor_lookup σ sz info :
  GenvAbi σ info -> GenvAbiFor σ sz info | 10.
Proof. by constructor. Qed.

(** Internal. [GenvAbi_refl] and [GenvAbiFor_refl] are not instances. Use
    them only in the proof of a statement that does not depend on the ABI,
    or in a proof that unfolds a BRiCk definition that mentions
    [genv_abi σ]. A statement must not get [genv_abi σ] from them. *)
Lemma GenvAbi_refl σ : GenvAbi σ (genv_abi σ).
Proof. by constructor. Qed.
Lemma GenvAbiFor_refl σ sz : GenvAbiFor σ sz (genv_abi σ).
Proof. constructor. exact: GenvAbi_refl. Qed.

Theorem genv_compat_submodule : forall m σ, m ⊧ σ -> sub_module m σ.(genv_tu).
Proof. by destruct 1. Qed.

#[global] Instance genv_compat_proper : Proper (flip sub_module ==> genv_leq ==> impl) genv_compat.
Proof.
  intros ?? Heq1 ?? [Heq2] [Heq3]; constructor.
  by rewrite Heq1 Heq3.
Qed.
#[global] Instance genv_compat_flip_proper : Proper (sub_module ==> flip genv_leq ==> flip impl) genv_compat.
Proof. solve_proper. Qed.

Lemma module_le_genv_tu_models X σ :
  module_le X (genv_tu σ) ->
  X ⊧ σ.
Proof.
  generalize (module_le_sound X (genv_tu σ)).
  unfold Is_true in *.
  case_match; try contradiction. intros.
  apply Build_genv_compat. assumption.
Qed.

(** ** One Definition Rule

    The "one definition rule" states that if a single program ([σ : genv]) contains
    two translation units that both declare/define the same type, then those two
    type declarations/definitions are consistent. That is, they are either the same
    or one is a declaration and the other is a definition.

    Current limitations:
    - This does not (currently) account for visibility, e.g. with anonymous namespaces
    - This lemma only covers type declarations.
 *)
Lemma ODR {σ tu1 tu2} :
    tu1 ⊧ σ ->
    tu2 ⊧ σ -> forall nm gd1 gd2,
        tu1.(types) !! nm = Some gd1 ->
        tu2.(types) !! nm = Some gd2 ->
        GlobDecl_compat gd1 gd2.
Proof.
  move => [Hsub1] [Hsub2] nm gd1 gd2 H1 H2.
  apply Hsub1 in H1 as [gd1' [Hlookup1 H1]].
  apply Hsub2 in H2 as [gd2' [Hlookup2 H2]].
  rewrite Hlookup1 in Hlookup2. simplify_eq.
  by eapply GlobDecl_ler_join.
Qed.

(** TODO deprecate this in favor of inlining it *)
Definition glob_def (σ : genv) (gn : name) : option GlobDecl :=
  σ.(genv_tu).(types) !! gn.

(** Every [translation_unit] carries [types_fields_nodup], so the records of
    every [genv] have members with distinct names. *)
Lemma glob_def_struct_nodup σ cls st :
  glob_def σ cls = Some (Gstruct st) -> NoDup (mem_name <$> st.(s_fields)).
Proof. apply: fields_nodup_struct. exact: types_fields_nodup. Qed.

Lemma glob_def_union_nodup σ cls u :
  glob_def σ cls = Some (Gunion u) -> NoDup (mem_name <$> u.(u_fields)).
Proof. apply: fields_nodup_union. exact: types_fields_nodup. Qed.

Lemma glob_def_vstruct_nodup σ cls vs :
  glob_def σ cls = Some (Gvstruct vs) -> NoDup (mem_name <$> vs.(vs_struct).(s_fields)).
Proof. apply: fields_nodup_vstruct. exact: types_fields_nodup. Qed.

(** With distinct names, a member is the first one with its name. *)
Lemma elem_of_members_list_find (fs : list Member) fld :
  NoDup (mem_name <$> fs) ->
  fld ∈ fs <->
  snd <$> list_find (fun m => m.(mem_name) = fld.(mem_name)) fs = Some fld.
Proof.
  move=> Hnd; split.
  - move=> /list_elem_of_lookup [j Hj].
    destruct (list_find _ fs) as [[i m]|] eqn:Hf => /=.
    + move: Hf => /list_find_Some [Hi [Heq _]]. f_equal.
      have ? : i = j.
      { apply: (NoDup_lookup _ _ _ (mem_name m) Hnd);
          by rewrite list_lookup_fmap ?Hi ?Hj /= ?Heq. }
      subst. congruence.
    + move: Hf => /list_find_None /Forall_forall Hnone.
      by case: (Hnone fld (list_elem_of_lookup_2 _ _ _ Hj)).
  - destruct (list_find _ fs) as [[i m]|] eqn:Hf => //= -[<-].
    move: Hf => /list_find_Some [Hi _]. exact: list_elem_of_lookup_2.
Qed.

Lemma glob_def_struct_elem_of σ cls st fld :
  glob_def σ cls = Some (Gstruct st) ->
  fld ∈ st.(s_fields) <->
  snd <$> list_find (fun m => m.(mem_name) = fld.(mem_name)) st.(s_fields) = Some fld.
Proof. move=> /glob_def_struct_nodup. exact: elem_of_members_list_find. Qed.

Lemma glob_def_union_elem_of σ cls u fld :
  glob_def σ cls = Some (Gunion u) ->
  fld ∈ u.(u_fields) <->
  snd <$> list_find (fun m => m.(mem_name) = fld.(mem_name)) u.(u_fields) = Some fld.
Proof. move=> /glob_def_union_nodup. exact: elem_of_members_list_find. Qed.

Lemma glob_def_vstruct_elem_of σ cls vs fld :
  glob_def σ cls = Some (Gvstruct vs) ->
  fld ∈ vs.(vs_struct).(s_fields) <->
  snd <$> list_find (fun m => m.(mem_name) = fld.(mem_name)) vs.(vs_struct).(s_fields) = Some fld.
Proof. move=> /glob_def_vstruct_nodup. exact: elem_of_members_list_find. Qed.

(*
Lemma glob_def_alt σ gn :
  glob_def σ gn = genv_type_table σ !! gn.
Proof. done. Qed.
*)

(* Supersedes glob_def_submodule *)
Lemma glob_def_genv_compat_struct {σ gn tu} {Hσ : tu ⊧ σ} st
  (Hl : tu.(types) !! gn = Some (Gstruct st)) :
  glob_def σ gn = Some (Gstruct st).
Proof. move: Hσ Hl => /genv_compat_submodule. apply: sub_module_preserves_gstruct. Qed.

Lemma glob_def_genv_compat_union {σ gn tu} {Hσ : tu ⊧ σ} st
  (Hl : tu.(types) !! gn = Some (Gunion st)) :
  glob_def σ gn = Some (Gunion st).
Proof. move: Hσ Hl => /genv_compat_submodule. apply: sub_module_preserves_gunion. Qed.

Lemma glob_def_genv_compat_opaque {σ gn tu} {Hσ : tu ⊧ σ} o
  (Hl : tu.(types) !! gn = Some (Gopaque o)) :
  glob_def σ gn = Some (Gopaque o).
Proof. move: Hσ Hl => /genv_compat_submodule. apply: sub_module_preserves_gopaque. Qed.

Lemma glob_def_genv_compat_vstruct {σ gn tu} {Hσ : tu ⊧ σ} vs
  (Hl : tu.(types) !! gn = Some (Gvstruct vs)) :
  glob_def σ gn = Some (Gvstruct vs).
Proof. move: Hσ Hl => /genv_compat_submodule. apply: sub_module_preserves_gvstruct. Qed.

Lemma glob_def_genv_compat_enum {σ gn tu} {Hσ : tu ⊧ σ} ty brs r
  (Hl : tu.(types) !! gn = Some (Genum ty brs r)) :
  exists brs', glob_def σ gn = Some (Genum ty brs' r).
Proof. move: Hσ Hl => /genv_compat_submodule. apply: sub_module_preserves_genum. Qed.

Lemma glob_def_genv_compat_constant {σ gn tu} {Hσ : tu ⊧ σ} ty e
  (Hl : tu.(types) !! gn = Some (Gconstant ty (Some e))) :
  glob_def σ gn = Some (Gconstant ty (Some e)).
Proof. move: Hσ Hl => /genv_compat_submodule. apply: sub_module_preserves_gconstant. Qed.

(* XXX rename/deprecate? *)
Theorem subModuleModels a b σ : b ⊧ σ -> sub_module a b -> a ⊧ σ.
Proof. by intros ? ->. Qed.

(* TODO: [type_of_field] -- only needed in one place?
(** compute the type of a [class] or [union] field *)
Section type_of_field.
  Context {σ: genv}.

  Definition type_of_field (cls : globname) (f : field_name) : option type :=
    match σ.(genv_tu) !! cls with
    | None => None
    | Some (Gstruct st) =>
      match List.find (fun m => bool_decide (f = m.(mem_name))) st.(s_fields) with
      | Some m => Some m.(mem_type)
      | _ => None
      end
    | Some (Gunion u) =>
      match List.find (fun m => bool_decide (f = m.(mem_name))) u.(u_fields) with
      | Some m => Some m.(mem_type)
      | _ => None
      end
    | _ => None
    end.

  Definition type_of_path (from : globname) (p : InitPath) : option type :=
    match p with
    | InitThis => Some (Tnamed from)
    | InitField fn => type_of_field from fn
    | InitBase gn => Some (Tnamed gn)
    | InitIndirect ls i =>
      (* this is a little bit awkward because we assume the correctness of
         the type annotations in the path
       *)
      (fix go (from : globname) (ls : _) : option type :=
         match ls with
         | nil => type_of_field from i
         | (_, gn) :: ls => go gn ls
         end) from ls
    end.

End type_of_field.
*)
