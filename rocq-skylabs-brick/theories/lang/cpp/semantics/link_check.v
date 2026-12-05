(*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)
Require Import stdpp.fin_maps.
Require Import stdpp.sorting.
Require Import Stdlib.Numbers.Cyclic.Int63.PrimInt63.
Require Export skylabs.prelude.base.
Require Import skylabs.prelude.avl.
Require Import skylabs.lang.cpp.syntax.
Require Export skylabs.lang.cpp.semantics.sub_module.

(** * Link-time checks

    A proof about one translation unit trusts the declarations that the unit
    sees: an <<extern>> variable or a function declaration gives the facts of
    its declared type ([denoteSymbol]). When units are linked into a program,
    another unit must define each such symbol with a compatible definition.
    [link_check tus] checks this for the units [tus] of a whole program, and
    lists the errors:

    - [Lmissing_definition n]: units declare [n], and no unit defines it.
    - [Lundefined_weak n]: the same, for a weak symbol: the linker resolves
      it to address 0, while BRiCk gives it a non-null address.
    - [Lsymbol_mismatch n]: an entry for [n] in a unit is not below the
      program's entry for [n] ([ObjValue_le]). The types differ (this includes
      an under-aligned definition, which has a [Trealigned] or [Tunsupported]
      type), or two units define [n] differently. This includes a weak
      definition that another unit replaces with a different one.
    - [Ltype_mismatch n]: an entry for the type [n] in a unit is not below the
      program's entry for [n] ([GlobDecl_le]).
    - [Labi_mismatch]: the units do not have the same ABI.
    - [Lredirected n t]: an <<alias>>, <<weakref>> or <<ifunc>> gives [n] the
      storage or code of another symbol ([link_target]). BRiCk does not yet
      support this in a linked program.
    - [Llink_name_mismatch n]: units give [n] different link names (an asm
      label in one unit only).
    - [Llink_name_clash sym n n']: the C++ names [n] and [n'] have the same
      link name [sym], so the linker binds them to one entity, while BRiCk
      keeps them apart. Examples are an asm label that names another symbol,
      and an <<extern "C">> function named as the mangled name of another
      function. In one unit, this includes symbols with internal linkage.
    - [Lreserved_link_name n sym]: the link name [sym] of [n] starts with
      <<_Z>>, but it is an asm label or a name that is not mangled. The
      compiler gives such names to entities that the units do not record
      ([reserved_link_name]).
    - [Lexception_mismatch n]: the entry for [n] in a unit and the program's
      entry have different exception specifications (<<noexcept>>).
    - [Linternal_shared n]: [n] has internal linkage in a unit, and another
      unit has a symbol [n] too. These are different entities, while BRiCk
      gives them a single address (SkyLabsAI/BRiCk#364).

    The program's entry for a name ([link_program]) is the largest entry of
    the units for that name, preferring definitions. If [link_check tus = []],
    every unit is a [sub_module] of [link_program tus]
    ([link_check_sub_module]), and each symbol of a unit has a definition in
    some unit that is above it ([link_check_definition]). In the logic, the
    declaration then gets its facts from the [denoteModule] of the defining
    unit ([denoteModule_link_check] in [logic/link_check.v]).

    Limits of this first increment:
    - The units must make up the whole program. Assembly code, linker scripts,
      linker-defined symbols and libraries are out of scope. (For example, the
      C library functions are declared without a definition, and the glibc
      headers give some of them asm labels.) So is a weak definition that a
      library replaces.
    - cpp2v records the link name of each variable and function it prints,
      but not of the special member functions that the parser adds
      ([Oimplicit_default_ctor] and others), so their link names are not
      checked.
    - Link names follow the Itanium ABI, and an asm label is taken as the
      link name with no platform prefix.
    - [Lreserved_link_name] covers only link names that start with <<_Z>>.
      The compiler and the C++ runtime also use symbols with other names,
      such as <<__clang_call_terminate>> (a hidden <<linkonce_odr>> helper
      that calls <<std::terminate>>) or <<__cxa_pure_virtual>> (which the
      vtable slot of a pure virtual function calls). A user definition with
      such a name replaces the code of the compiler or the runtime, and
      [link_check] does not report it. These names are reserved
      identifiers, but freestanding code (for example NOVA) defines some of
      them on purpose, so [link_check] does not reject them.
 *)

(** ** The program's tables *)

(** Lemmas about [NM], which has no [FinMap] instance. *)
Section nm.
  Context {T : Type}.
  Implicit Types (m : NM.t T) (n : name).

  Lemma nm_lookup_insert_eq m n v : <[n := v]> m !! n = Some v.
  Proof. apply NM.find_1, NM.add_1, NM.Key.eq_refl. Qed.

  Lemma nm_lookup_insert_ne m n n' v : n <> n' -> <[n := v]> m !! n' = m !! n'.
  Proof.
    move=> Hne. have Hk : ~ NM.Key.eq n n' by move=> /NM.eqL.
    rewrite /lookup /NM.map_lookup /insert /NM.map_insert.
    case Hm: (NM.find n' m) => [e|].
    - apply NM.find_1. apply: NM.add_2 Hk _. exact: NM.find_2.
    - case Ha: (NM.find n' (NM.add n v m)) => [e|//].
      have H := NM.find_1 (NM.add_3 Hk (NM.find_2 Ha)). congruence.
  Qed.

  Lemma nm_elements_lookup m n v : List.In (n, v) (NM.elements m) -> m !! n = Some v.
  Proof.
    move=> Hin. rewrite /lookup /NM.map_lookup.
    apply NM.find_1, NM.elements_2, SetoidList.InA_alt.
    exists (n, v). split; [split; [apply NM.Key.eq_refl|done]|done].
  Qed.
End nm.

Section join.
  Context {T : Type} (le : T -> T -> bool).
  Implicit Types (m t : NM.t T) (n k : name).

  (** [join_entry n v m] adds the entry [v] for [n] to [m]. If [m] has an
      entry for [n] already, [v] replaces it when it is [le] [v]. *)
  Definition join_entry (n : name) (v : T) (m : NM.t T) : NM.t T :=
    match m !! n with
    | Some v' => if le v' v then <[n := v]> m else m
    | None => <[n := v]> m
    end.

  Lemma join_entry_lookup k x m n v :
    join_entry k x m !! n = Some v -> m !! n = Some v \/ (k = n /\ x = v).
  Proof.
    rewrite /join_entry.
    case: (m !! k) => [v'|]; [case: (le v' x)|]; try by left.
    all: destruct (decide (k = n)) as [<-|Hne];
      [rewrite nm_lookup_insert_eq => -[->]; by right
      |rewrite nm_lookup_insert_ne //; by left].
  Qed.

  (** [join p m t] adds to [m] the entries of [t] that satisfy [p]. *)
  Definition join (p : T -> bool) (m t : NM.t T) : NM.t T :=
    NM.fold (fun n v m => if p v then join_entry n v m else m) t m.

  Lemma join_lookup p m t n v :
    join p m t !! n = Some v -> m !! n = Some v \/ t !! n = Some v.
  Proof.
    rewrite /join NM.fold_1.
    enough (H : forall (l : list (name * T)) (m' : NM.t T),
        fold_left (fun a q => if p q.2 then join_entry q.1 q.2 a else a) l m' !! n = Some v ->
        m' !! n = Some v \/ List.In (n, v) l).
    { move=> Hj. destruct (H _ _ Hj) as [?|Hin]; [by left|right]. exact: nm_elements_lookup Hin. }
    elim=> [|[k x] l IH] m' /=; first by left.
    move=> /IH [|]; last by right; right.
    case: (p x); last by left.
    move=> /join_entry_lookup [|[-> ->]]; by [left|right; left].
  Qed.

  (** [join_units p proj m tus] joins the tables [proj tu] of the units [tus]
      into [m], in order. *)
  Definition join_units (p : T -> bool) (proj : translation_unit -> NM.t T)
      (m : NM.t T) (tus : list translation_unit) : NM.t T :=
    List.fold_left (fun m tu => join p m (proj tu)) tus m.

  Lemma join_units_lookup p proj m tus n v :
    join_units p proj m tus !! n = Some v ->
    m !! n = Some v \/ exists tu, tu ∈ tus /\ proj tu !! n = Some v.
  Proof.
    rewrite /join_units. elim: tus m => [|tu tus IH] m /=; first by move=> ?; left.
    move=> /IH [/join_lookup [?|?]|[tu' [? ?]]]; first by left.
    - right. exists tu. split; [apply elem_of_cons; by left|done].
    - right. exists tu'. split; [apply elem_of_cons; by right|done].
  Qed.
End join.

(** The program's symbols: the definitions of the units first, then the
    declarations that no unit defines. *)
Definition program_symbols (tus : list translation_unit) : symbol_table :=
  let defs := join_units ObjValue_le ObjValue_is_definition symbols ∅ tus in
  join_units ObjValue_le (fun _ => true) symbols defs tus.

Definition program_types (tus : list translation_unit) : type_table :=
  join_units GlobDecl_le (fun _ => true) types ∅ tus.

Definition program_abi (tus : list translation_unit) : abi.t :=
  if tus is tu :: _ then tu.(abi) else abi.abi_default.

(** [link_program tus] is the program that the units [tus] make up, as far as
    [sub_module] sees it. *)
Definition link_program (tus : list translation_unit) : translation_unit :=
  makeTranslationUnit (program_symbols tus) (program_types tus) ∅ []
    (List.concat (List.map asserts tus)) (program_abi tus) ∅ ∅ ∅ ∅ [] ∅.

Lemma program_symbols_lookup tus n v :
  program_symbols tus !! n = Some v ->
  exists tu, tu ∈ tus /\ tu.(symbols) !! n = Some v.
Proof.
  rewrite /program_symbols /= => Hp.
  case: (join_units_lookup _ _ _ _ _ _ _ Hp) => [Hd|//].
  case: (join_units_lookup _ _ _ _ _ _ _ Hd) => [Hm|//].
  by vm_compute in Hm.
Qed.

(** ** The check *)

Variant link_error : Set :=
| Lmissing_definition (n : obj_name)
| Lsymbol_mismatch (n : obj_name)
| Ltype_mismatch (n : globname)
| Labi_mismatch
| Lredirected (n : obj_name) (t : link_target)
| Lundefined_weak (n : obj_name)
| Llink_name_mismatch (n : obj_name)
| Llink_name_clash (sym : PrimString.string) (n n' : obj_name)
| Linternal_shared (n : obj_name)
| Lexception_mismatch (n : obj_name)
| Lreserved_link_name (n : obj_name) (sym : PrimString.string).
#[global] Instance link_error_eq_dec : EqDecision link_error.
Proof. solve_decision. Defined.

(** The names [n] whose entry in [syms] is not a definition. *)
Definition missing_definitions (syms : symbol_table) : list obj_name :=
  List.map fst
    (sub_module_mismatch.table_mismatches (fun _ v => ObjValue_is_definition v) syms syms).

Lemma missing_definitions_nil syms :
  missing_definitions syms = [] ->
  forall n v, syms !! n = Some v -> ObjValue_is_definition v = true.
Proof.
  move=> /List.map_eq_nil /sub_module_mismatch.table_mismatches_nil_iff H n v Hn.
  have [v' [Hn' Hd]] := H n v Hn. rewrite Hn in Hn'. by case: Hn' => ->.
Qed.

Definition abi_errors (tus : list translation_unit) : list link_error :=
  if List.forallb (fun tu => bool_decide (tu.(abi) = program_abi tus)) tus then []
  else [Labi_mismatch].

(** Since C++17 the exception specification is part of the type of a
    function, so a declaration and the definition must agree on it
    ([basic.link]/11). [ObjValue_le] does not compare it for a declaration,
    and the logic uses the one of the declaration ([can_throw] in
    [logic/new_delete.v]). *)
Definition exception_spec_agree (a b : exception_spec.t) : bool :=
  match a, b with
  | exception_spec.Unknown, _ | _, exception_spec.Unknown => true
  | _, _ => bool_decide (a = b)
  end.

(** The errors of the unit [tu] against the program [prog]. *)
Definition unit_errors (prog : translation_unit) (tu : translation_unit) : list link_error :=
  List.map (fun p => Ltype_mismatch p.1)
    (sub_module_mismatch.table_mismatches GlobDecl_le tu.(types) prog.(types)) ++
  List.map (fun p => Lsymbol_mismatch p.1)
    (sub_module_mismatch.table_mismatches ObjValue_le tu.(symbols) prog.(symbols)) ++
  List.concat (List.map (fun p => if p.2.(li_target) is Some t then [Lredirected p.1 t] else [])
    (NM.elements tu.(symbol_links))) ++
  List.concat (List.map (fun p =>
    match prog.(symbols) !! p.1 with
    | Some o => if exception_spec_agree (can_throw p.2) (can_throw o) then []
               else [Lexception_mismatch p.1]
    | None => []
    end) (NM.elements tu.(symbols))).

(** Whether a unit marks [n] weak. *)
Definition is_weak (tus : list translation_unit) (n : obj_name) : bool :=
  List.existsb (fun tu => if tu.(symbol_links) !! n is Some li then li.(li_weak) else false) tus.

(** A declaration without a definition. The linker resolves a weak one to
    address 0. *)
Definition missing_error (tus : list translation_unit) (n : obj_name) : link_error :=
  if is_weak tus n then Lundefined_weak n else Lmissing_definition n.

(** The symbols of a unit with their link names. *)
Definition unit_links (tu : translation_unit) : list (obj_name * PrimString.string) :=
  List.map (fun p => (p.1, p.2.(li_symbol))) (NM.elements tu.(symbol_links)).

(** The symbols of the units with external linkage, with their link names. *)
Definition external_links (tus : list translation_unit) : list (obj_name * PrimString.string) :=
  List.concat (List.map (fun tu =>
    List.concat (List.map (fun p => if p.2.(li_internal) then [] else [(p.1, p.2.(li_symbol))])
      (NM.elements tu.(symbol_links)))) tus).

(** The Itanium ABI reserves link names that start with <<_Z>> for mangled
    names. The compiler also gives such names to entities that the units do
    not record: the base-object and deleting variants of constructors and
    destructors, vtables, typeinfo, guard variables and thunks. An asm
    label or a name that is not mangled (<<extern "C">>) that starts with
    <<_Z>> can replace or use one of them, so [link_name_clashes] cannot see
    the clash. *)
Definition reserved_link_name (li : link_info) : bool :=
  negb li.(li_mangled) && bool_decide (PrimString.sub li.(li_symbol) 0%uint63 2%uint63 = "_Z"%pstring).

Definition reserved_link_names (tus : list translation_unit) : list link_error :=
  List.concat (List.map (fun tu =>
    List.concat (List.map (fun p =>
      if reserved_link_name p.2 then [Lreserved_link_name p.1 p.2.(li_symbol)] else [])
      (NM.elements tu.(symbol_links)))) tus).

(** The units must give a C++ name a single link name. *)
Definition link_name_mismatches (links : list (obj_name * PrimString.string)) : list link_error :=
  (List.fold_left (fun '(m, errs) '(n, sym) =>
     match m !! n with
     | Some sym' => if bool_decide (sym = sym') then (m, errs) else (m, Llink_name_mismatch n :: errs)
     | None => (<[n := sym]> m, errs)
     end) links (∅ : NM.t PrimString.string, [])).2.

Definition link_name_le (x y : obj_name * PrimString.string) : Prop :=
  PrimString.compare x.2 y.2 <> Gt.
#[local] Instance link_name_le_dec : RelDecision link_name_le :=
  fun x y => decide (PrimString.compare x.2 y.2 <> Gt).

(** The units must not give two C++ names the same link name: the linker
    would bind both to one entity, while BRiCk keeps them apart. *)
Definition link_name_clashes (links : list (obj_name * PrimString.string)) : list link_error :=
  let fix go (first : obj_name * PrimString.string) (l : list (obj_name * PrimString.string)) :=
    match l with
    | [] => []
    | p :: l =>
      if bool_decide (p.2 = first.2) then
        if bool_decide (p.1 = first.1) then go first l
        else Llink_name_clash p.2 first.1 p.1 :: go first l
      else go p l
    end in
  match merge_sort link_name_le links with
  | [] => []
  | p :: l => go p l
  end.

(** A name with internal linkage denotes a different entity in each unit,
    while BRiCk gives it a single address (SkyLabsAI/BRiCk#364). So at most
    one unit can have a symbol of that name. *)
Definition internal_errors (tus : list translation_unit) : list link_error :=
  let internal : NM.t unit :=
    List.fold_left (fun m tu =>
      NM.fold (fun n li m => if li.(li_internal) then <[n := ()]> m else m) tu.(symbol_links) m)
      tus ∅ in
  NM.fold (fun n _ errs =>
    if Nat.leb 2 (length (List.filter (fun tu => if tu.(symbols) !! n is Some _ then true else false) tus))
    then Linternal_shared n :: errs else errs) internal [].

Definition link_check (tus : list translation_unit) : list link_error :=
  let prog := link_program tus in
  let links := external_links tus in
  abi_errors tus ++
  List.concat (List.map (unit_errors prog) tus) ++
  List.map (missing_error tus) (missing_definitions prog.(symbols)) ++
  link_name_mismatches links ++
  (* In one unit, the assembler binds a link name to the symbol of that unit
     that has it, also when it has internal linkage. *)
  remove_dups (link_name_clashes links ++
    List.concat (List.map (fun tu => link_name_clashes (unit_links tu)) tus)) ++
  internal_errors tus ++ reserved_link_names tus.

(** ** Soundness *)

Lemma concat_map_nil {A B} (f : A -> list B) l :
  List.concat (List.map f l) = [] -> forall x, x ∈ l -> f x = [].
Proof.
  elim: l => [|y l IH] /=; first by move=> _ x /elem_of_nil.
  move=> /app_eq_nil [Hy Hl] x /elem_of_cons [->|]; [done|exact: IH Hl x].
Qed.

Section link_check_nil.
  Context (tus : list translation_unit) (Hok : link_check tus = []).

  Lemma link_check_unit_errors tu :
    tu ∈ tus -> unit_errors (link_program tus) tu = [].
  Proof using Hok.
    move=> Htu. move: Hok. rewrite /link_check /= => /app_eq_nil [_ /app_eq_nil [Hu _]].
    exact: (concat_map_nil _ _ Hu tu Htu).
  Qed.

  Lemma link_check_symbols tu n o :
    tu ∈ tus -> tu.(symbols) !! n = Some o ->
    exists o', program_symbols tus !! n = Some o' /\ ObjValue_ler o o'.
  Proof using Hok.
    move=> /link_check_unit_errors /app_eq_nil [_ /app_eq_nil [/List.map_eq_nil Hs _]] Hn.
    exact: (proj1 (sub_module_mismatch.table_mismatches_nil_iff _ _ _) Hs n o Hn).
  Qed.

  Lemma link_check_program_definitions n o :
    program_symbols tus !! n = Some o -> ObjValue_is_definition o = true.
  Proof using Hok.
    move: Hok. rewrite /link_check /= => /app_eq_nil [_ /app_eq_nil [_ /app_eq_nil [/List.map_eq_nil Hm _]]].
    exact: missing_definitions_nil.
  Qed.

  (** Every unit is a [sub_module] of the program that the units make up. *)
  Lemma link_check_sub_module tu :
    tu ∈ tus -> sub_module tu (link_program tus).
  Proof using Hok.
    move=> Htu. have Hu := link_check_unit_errors tu Htu.
    move: Hu => /app_eq_nil [/List.map_eq_nil Ht /app_eq_nil [/List.map_eq_nil Hs _]].
    constructor.
    - move=> gn gv Hg.
      have [gv' [? Hle]] := proj1 (sub_module_mismatch.table_mismatches_nil_iff _ _ _) Ht gn gv Hg.
      exists gv'. by rewrite /GlobDecl_ler Hle.
    - exact: (proj1 (sub_module_mismatch.table_mismatches_nil_iff _ _ _) Hs).
    - rewrite /asserts_le List.Forall_forall => a Ha /=.
      apply list_elem_of_In, List.in_concat. exists tu.(asserts).
      split; [apply List.in_map, list_elem_of_In, Htu|done].
    - move: Hok. rewrite /link_check /abi_errors /= => /app_eq_nil [+ _].
      case Hall: List.forallb; last by inversion 1. move=> _ /=.
      move: Hall => /List.forallb_forall /(_ tu (proj1 (list_elem_of_In _ _) Htu)).
      by move=> /bool_decide_eq_true.
  Qed.

  (** Each symbol of a unit has a definition in some unit that is above it. *)
  Lemma link_check_definition tu n o :
    tu ∈ tus -> tu.(symbols) !! n = Some o ->
    exists tu' o', tu' ∈ tus /\ tu'.(symbols) !! n = Some o' /\
      ObjValue_is_definition o' = true /\ ObjValue_ler o o'.
  Proof using Hok.
    move=> Htu Hn.
    have [o' [Hp Hle]] := link_check_symbols tu n o Htu Hn.
    have [tu' [Htu' Hn']] := program_symbols_lookup tus n o' Hp.
    exists tu', o'. split_and! => //. exact: link_check_program_definitions.
  Qed.

  Lemma link_check_defines_symbol tu n o :
    tu ∈ tus -> tu.(symbols) !! n = Some o ->
    exists tu', tu' ∈ tus /\ defines_symbol tu' n = true.
  Proof using Hok.
    move=> Htu Hn.
    have [tu' [o' [? [Hn' [Hdef _]]]]] := link_check_definition tu n o Htu Hn.
    exists tu'. split; first done. by rewrite /defines_symbol Hn'.
  Qed.

  (** The units agree on the types they share. *)
  Lemma link_check_types_compat tu1 tu2 gn gd1 gd2 :
    tu1 ∈ tus -> tu2 ∈ tus ->
    tu1.(types) !! gn = Some gd1 -> tu2.(types) !! gn = Some gd2 ->
    GlobDecl_compat gd1 gd2.
  Proof using Hok.
    move=> H1 H2. apply: sub_modules_agree_globdecl; exact: link_check_sub_module.
  Qed.
End link_check_nil.
