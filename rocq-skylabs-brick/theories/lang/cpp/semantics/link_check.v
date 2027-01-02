(*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)
Require Import stdpp.fin_maps.
Require Import stdpp.sorting.
Require Import Stdlib.Numbers.Cyclic.Int63.Uint63.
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
      This does not show whether a unit uses [n]: a program may declare a
      function that it never calls, and a header declares many. If a unit uses
      [n], a library must define it, or the program does not link.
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
      The error lists [n] and [n'] in the order of [compareN].
    - [Lreserved_link_name n sym]: the link name [sym] of [n] starts with
      <<_Z>>, but it is an asm label or a name that is not mangled. The
      compiler gives such names to entities that the units do not record
      ([reserved_link_name]).
    - [Lunsupported_link_name n sym]: an asm label (or an unmangled name) [sym]
      of [n] for which the units do not show what the linker binds
      ([unsupported_link_name]).
    - [Lexception_mismatch n]: the entry for [n] in a unit and the program's
      entry have different exception specifications (<<noexcept>>).
    - [Linternal_shared n]: [n] has internal linkage in a unit, and another
      unit has a symbol [n] too, or two units share a unit-specific type
      without a unit id. <<--unit-id>> marks namespace indices and names
      with internal linkage, including in headers (SkyLabsAI/BRiCk#364).

    - [Lunsupported_symbol n]: a unit has a symbol [n] that BRiCk does not
      support (cpp2v rejects the function, or the parser drops the name), and
      another unit has a supported entry for [n]. A reference to [n] in the
      first unit would get the facts of the other entry, and the linker can
      choose the unsupported definition for both units.

    The program's entry for a name ([link_program]) is the largest entry of
    the units for that name, preferring definitions. The units are
    [link_compatible] if [link_check] reports no error except missing
    definitions. Then every unit is a [sub_module] of [link_program tus]
    ([link_check_sub_module]), and each symbol of a unit that the program
    defines ([program_defines]) has a definition in some unit that is above it
    ([link_check_definition]). In the logic, the declaration then gets its
    facts from the [denoteModule] of the defining unit
    ([denoteModule_link_check] in [logic/link_check.v]).

    Limits of this first increment:
    - The units must make up the whole program. Assembly code, linker scripts,
      linker-defined symbols and libraries are out of scope. (For example, the
      C library functions are declared without a definition, and the glibc
      headers give some of them asm labels.) So is a weak definition that a
      library replaces.
    - [Lmissing_definition] does not distinguish the declarations that no unit
      uses. These include the implicit special members that are not trivial
      and that no unit uses: without elaboration, cpp2v prints them without a
      body.
    - cpp2v records the link name of each variable and function it prints,
      but not of the special member functions that the parser adds
      ([Oimplicit_default_ctor] and others), so their link names are not
      checked.
    - Link names follow the Itanium ABI, and an asm label is taken as the
      link name with no platform prefix (Mach-O and some other targets add
      <<_>> to the names that are not labels).
    - A definition that the compiler does not emit (<<gnu_inline>>, or an
      <<extern template>>) counts as a definition.
    - A unit without link information (made by [minimize] or [class_unit], and
      not by cpp2v) passes all the checks of link names.
    - Some correct programs get an error: two units that use the same name for
      different types without external linkage (for example two <<typedef>>s)
      get [Ltype_mismatch], an <<extern "C">> name with non-ASCII characters
      gets [Lunsupported_link_name], and a unit that defines a builtin function such as
      <<memcpy>> for another unit gets [Lsymbol_mismatch].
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
  join_units ObjValue_le (fun v => negb (ObjValue_is_definition v)) symbols defs tus.

Definition program_types (tus : list translation_unit) : type_table :=
  join_units GlobDecl_le (fun _ => true) types ∅ tus.

Definition program_abi (tus : list translation_unit) : abi.t :=
  if tus is tu :: _ then tu.(abi) else abi.abi_default.

(** [link_program tus] is the program that the units [tus] make up, as far as
    [sub_module] sees it. *)
Definition link_program (tus : list translation_unit) : translation_unit :=
  makeTranslationUnit [] (program_symbols tus) (program_types tus) ∅ []
    (List.flat_map asserts tus) (program_abi tus) ∅ ∅ ∅ ∅ [].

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
| Lreserved_link_name (n : obj_name) (sym : PrimString.string)
| Lunsupported_link_name (n : obj_name) (sym : PrimString.string)
| Lunsupported_symbol (n : obj_name).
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

(** Whether some unit defines [n]. *)
Definition program_defines (tus : list translation_unit) (n : obj_name) : bool :=
  defines_symbol (link_program tus) n.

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
  List.flat_map (fun '(n, li) => if li.(li_target) is Some t then [Lredirected n t] else [])
    tu.(symbol_links) ++
  List.flat_map (fun '(n, o) =>
    match prog.(symbols) !! n with
    | Some o' => if exception_spec_agree (can_throw o) (can_throw o') then []
                else [Lexception_mismatch n]
    | None => []
    end) (NM.elements tu.(symbols)).

(** The names that a unit marks weak. *)
Definition weak_names (tus : list translation_unit) : NM.t unit :=
  List.fold_left (fun m tu =>
    List.fold_left (fun m '(n, li) => if li.(li_weak) then <[n := ()]> m else m)
      tu.(symbol_links) m) tus ∅.

(** A declaration without a definition. The linker resolves a weak one to
    address 0. *)
Definition missing_error (weak : NM.t unit) (n : obj_name) : link_error :=
  if weak !! n is Some _ then Lundefined_weak n else Lmissing_definition n.

Definition has_symbol (tu : translation_unit) (n : obj_name) : bool :=
  if tu.(symbols) !! n is Some _ then true else false.

(** The unsupported symbols of a unit against the program [prog]: see
    [Lunsupported_symbol]. This includes a symbol with internal linkage: the
    unit's references to it would get the facts of the other unit's symbol. *)
Definition unsupported_symbols (prog : translation_unit) (tus : list translation_unit) : list link_error :=
  List.flat_map (fun tu =>
    List.flat_map (fun '(n, _) =>
      if has_symbol tu n then [] else
      if has_symbol prog n then [Lunsupported_symbol n] else [])
      tu.(symbol_links)) tus.

(** The C++ name includes any signature, template arguments and key.
    A function template instance carries the template's signature.
    The link name is the complete symbol from Clang, including any ABI
    details that the signature omits. *)
Definition link : Set := obj_name * PrimString.string.

(** The symbols of a unit with their link names. *)
Definition unit_links (tu : translation_unit) : list link :=
  List.map (fun '(n, li) => (n, li.(li_symbol))) tu.(symbol_links).

(** The symbols of the units with external linkage, with their link names. *)
Definition external_links (tus : list translation_unit) : list link :=
  List.flat_map (fun tu =>
    List.flat_map (fun '(n, li) => if li.(li_internal) then [] else [(n, li.(li_symbol))])
      tu.(symbol_links)) tus.

(** The Itanium ABI reserves link names that start with <<_Z>> for mangled
    names. The compiler also gives such names to entities that the units do
    not record: the base-object and deleting variants of constructors and
    destructors, vtables, typeinfo, guard variables and thunks. An asm
    label or a name that is not mangled (<<extern "C">>) that starts with
    <<_Z>> can replace or use one of them, so [link_name_clashes] cannot see
    the clash. *)
Definition reserved_link_name (li : link_info) : bool :=
  if li.(li_mangled) then false
  else bool_decide (PrimString.sub li.(li_symbol) 0%uint63 2%uint63 = "_Z"%pstring).

Definition reserved_link_names (tus : list translation_unit) : list link_error :=
  List.flat_map (fun tu =>
    List.flat_map (fun '(n, li) =>
      if reserved_link_name li then [Lreserved_link_name n li.(li_symbol)] else [])
      tu.(symbol_links)) tus.

(** The characters of a plain symbol name: letters, digits, <<_>> and <<$>>.
    Not <<.>>: the compiler gives names with a dot to symbols that the units do
    not record, such as <<f.default.1>> (a clone for <<target_clones>>),
    <<.str>> (a string literal) and <<llvm.ctpop.i32>> (an intrinsic). *)
Definition is_symbol_char (c : PrimString.char63) : bool :=
  let within lo hi := ((lo <=? c) && (c <=? hi))%uint63 in
  within 97%uint63 122%uint63 || within 65%uint63 90%uint63 || within 48%uint63 57%uint63 ||
  (c =? 95)%uint63 || (c =? 36)%uint63.

Definition is_plain_symbol (sym : PrimString.string) : bool :=
  let fix go (fuel : nat) (i : int) : bool :=
    match fuel with
    | O => true
    | S fuel => is_symbol_char (PrimString.get sym i) && go fuel (i + 1)%uint63
    end in
  go (Z.to_nat (Uint63.to_Z (PrimString.length sym))) 0%uint63.

(** A constructor has a signature and a destructor has none. [name_base]
    removes the signature, template arguments and any key of the function.
    It keeps the class scope. *)
Definition is_ctor_or_dtor (n : name) : bool :=
  match name_base n with
  | Nscoped _ Nctor | Nscoped _ Ndtor => true
  | _ => false
  end.

(** The assembler and the linker interpret some labels: <<f@@V1>> defines a
    version of [f], for example. So only a plain symbol name is supported. On
    a constructor or destructor, clang gives the label to all the variants
    (complete object, base object, deleting), which then have the code of one
    of them. *)
Definition unsupported_link_name (n : obj_name) (li : link_info) : bool :=
  (* [vm_compute] evaluates both arguments of [&&], and most names are mangled. *)
  if li.(li_mangled) then false
  else is_ctor_or_dtor n || negb (is_plain_symbol li.(li_symbol)).

Definition unsupported_link_names (tus : list translation_unit) : list link_error :=
  List.flat_map (fun tu =>
    List.flat_map (fun '(n, li) =>
      if unsupported_link_name n li then [Lunsupported_link_name n li.(li_symbol)] else [])
      tu.(symbol_links)) tus.

(** Units must agree on the link name of each C++ name with external
    linkage. [unsupported_symbols] checks names that the parser drops.
    [link_name_clashes] still checks their link names. *)
Definition link_name_mismatches (tus : list translation_unit) : list link_error :=
  (List.fold_left (fun acc tu =>
     List.fold_left (fun '(m, errs) '(n, li) =>
       if li.(li_internal) || negb (has_symbol tu n) then (m, errs) else
       match m !! n with
       | Some sym => if bool_decide (sym = li.(li_symbol)) then (m, errs)
                    else (m, Llink_name_mismatch n :: errs)
       | None => (<[n := li.(li_symbol)]> m, errs)
       end) tu.(symbol_links) acc) tus (∅ : NM.t PrimString.string, [])).2.

(** Orders by link name, then by C++ name. *)
Definition link_leb (x y : link) : bool :=
  match PrimString.compare x.2 y.2 with
  | Lt => true
  | Eq => if compare.compareN x.1 y.1 is Gt then false else true
  | Gt => false
  end.
#[local] Instance link_leb_dec : RelDecision (fun x y => Is_true (link_leb x y)) :=
  fun x y => decide (Is_true (link_leb x y)).

(** The units must not give two C++ names the same link name: the linker
    would bind both to one entity, while BRiCk keeps them apart. *)
Definition link_name_clashes (links : list link) : list link_error :=
  let fix go (last : link) (l : list link) :=
    match l with
    | [] => []
    | p :: l =>
      if bool_decide (p.2 = last.2) && negb (bool_decide (p.1 = last.1))
      then Llink_name_clash p.2 last.1 p.1 :: go p l
      else go p l
    end in
  match merge_sort (fun x y => Is_true (link_leb x y)) links with
  | [] => []
  | p :: l => go p l
  end.

(** Whether [n] has a unit-specific component without a unit id. *)
Fixpoint unit_specific (n : name) : bool :=
  match n with
  | Nglobal Nanonymous | Nscoped _ Nanonymous => true
  | Nglobal (Nstatic u _) => PrimString.eqb u ""%pstring
  | Nscoped n (Nstatic u _) => PrimString.eqb u ""%pstring || unit_specific n
  | Nscoped n _ | Nfunction n _ | Ninst n _ | Nkeyed n _ => unit_specific n
  | _ => false
  end.

(** The [internal] names that more than one table has. *)
Definition shared_names {V} (internal : name -> bool) (ts : list (NM.t V)) : list link_error :=
  (List.fold_left (fun acc t =>
     NM.fold (fun n _ '(seen, errs) =>
       if internal n then
         if seen !! n is Some _ then (seen, Linternal_shared n :: errs)
         else (<[n := ()]> seen, errs)
       else (seen, errs)) t acc) ts (∅ : NM.t unit, [])).2.

(** BRiCk gives each name a single address. A name with internal linkage
    can occur in only one unit, even if two definitions agree. In the same
    way, each unit has its own namespace indices and unnamed namespaces. *)
Definition internal_errors (tus : list translation_unit) : list link_error :=
  let internal : NM.t unit :=
    List.fold_left (fun m tu =>
      List.fold_left (fun m '(n, li) => if li.(li_internal) then <[n := ()]> m else m)
        tu.(symbol_links) m) tus ∅ in
  shared_names (fun n => if internal !! n is Some _ then true else false) (List.map symbols tus) ++
  shared_names unit_specific (List.map types tus).

Definition link_check (tus : list translation_unit) : list link_error :=
  let prog := link_program tus in
  abi_errors tus ++
  List.flat_map (unit_errors prog) tus ++
  List.map (missing_error (weak_names tus)) (missing_definitions prog.(symbols)) ++
  (* Two units can give the same error. *)
  remove_dups (
    unsupported_symbols prog tus ++
    link_name_mismatches tus ++
    link_name_clashes (external_links tus) ++
    (* In one unit, the assembler binds a link name to the symbol of that unit
       that has it, also when it has internal linkage. *)
    List.flat_map (fun tu => link_name_clashes (unit_links tu)) tus ++
    internal_errors tus ++ reserved_link_names tus ++ unsupported_link_names tus).

(** Whether [e] says only that no unit defines a symbol. *)
Definition is_missing_error (e : link_error) : bool :=
  match e with
  | Lmissing_definition _ | Lundefined_weak _ => true
  | _ => false
  end.

(** The units agree with each other, but some of their declarations may have
    no definition. *)
Definition link_compatible (tus : list translation_unit) : bool :=
  List.forallb is_missing_error (link_check tus).

(** ** Soundness *)

Lemma link_check_nil_compatible tus : link_check tus = [] -> link_compatible tus = true.
Proof. by rewrite /link_compatible => ->. Qed.

Lemma link_check_nil_defines tus tu n o :
  link_check tus = [] -> tu ∈ tus -> tu.(symbols) !! n = Some o ->
  program_defines tus n = true.
Proof.
  rewrite /link_check /= => /app_eq_nil [_ /app_eq_nil [Hu /app_eq_nil [/List.map_eq_nil Hm _]]].
  move=> /list_elem_of_In Htu Hn.
  have Hs : sub_module_mismatch.table_mismatches ObjValue_le tu.(symbols) (program_symbols tus) = [].
  { case E: sub_module_mismatch.table_mismatches => [//|p l]. exfalso.
    suff : List.In (Lsymbol_mismatch p.1) [] by [].
    rewrite -Hu. apply List.in_flat_map. exists tu. split; first done.
    rewrite /unit_errors /= E !List.in_app_iff /=. auto. }
  have [o' [Hp _]] := proj1 (sub_module_mismatch.table_mismatches_nil_iff _ _ _) Hs n o Hn.
  rewrite /program_defines /defines_symbol /= Hp. exact: missing_definitions_nil Hm _ _ Hp.
Qed.

Section link_compatible.
  Context (tus : list translation_unit) (Hok : link_compatible tus = true).

  Lemma link_compatible_no_error e : List.In e (link_check tus) -> is_missing_error e = true.
  Proof using Hok. exact: (proj1 (List.forallb_forall _ _) Hok). Qed.

  Lemma link_compatible_unit_error tu e :
    tu ∈ tus -> List.In e (unit_errors (link_program tus) tu) -> is_missing_error e = true.
  Proof using Hok.
    move=> /list_elem_of_In Htu He. apply link_compatible_no_error.
    rewrite /link_check !List.in_app_iff. right; left. apply List.in_flat_map. by exists tu.
  Qed.

  Lemma link_check_types tu :
    tu ∈ tus ->
    sub_module_mismatch.table_mismatches GlobDecl_le tu.(types) (program_types tus) = [].
  Proof using Hok.
    move=> Htu. case E: sub_module_mismatch.table_mismatches => [//|p l].
    have := link_compatible_unit_error tu (Ltype_mismatch p.1) Htu.
    rewrite /unit_errors /= E !List.in_app_iff /= => H. by discriminate H; auto.
  Qed.

  Lemma link_check_symbols tu :
    tu ∈ tus ->
    sub_module_mismatch.table_mismatches ObjValue_le tu.(symbols) (program_symbols tus) = [].
  Proof using Hok.
    move=> Htu. case E: sub_module_mismatch.table_mismatches => [//|p l].
    have := link_compatible_unit_error tu (Lsymbol_mismatch p.1) Htu.
    rewrite /unit_errors /= E !List.in_app_iff /= => H. by discriminate H; auto.
  Qed.

  Lemma link_check_abi tu : tu ∈ tus -> tu.(abi) = program_abi tus.
  Proof using Hok.
    move=> /list_elem_of_In Htu. have := link_compatible_no_error Labi_mismatch.
    rewrite /link_check /abi_errors List.in_app_iff.
    case Hall: List.forallb => /= H; last by discriminate H; auto.
    exact: bool_decide_eq_true_1 (proj1 (List.forallb_forall _ _) Hall tu Htu).
  Qed.

  (** Every unit is a [sub_module] of the program that the units make up. *)
  Lemma link_check_sub_module tu :
    tu ∈ tus -> sub_module tu (link_program tus).
  Proof using Hok.
    move=> Htu.
    have Ht := proj1 (sub_module_mismatch.table_mismatches_nil_iff _ _ _) (link_check_types tu Htu).
    have Hs := proj1 (sub_module_mismatch.table_mismatches_nil_iff _ _ _) (link_check_symbols tu Htu).
    constructor.
    - move=> gn gv /Ht [gv' [? Hle]]. exists gv'. by rewrite /GlobDecl_ler Hle.
    - exact: Hs.
    - rewrite /asserts_le List.Forall_forall => a Ha /=.
      apply list_elem_of_In, List.in_flat_map. exists tu. split; [exact/list_elem_of_In|done].
    - exact: link_check_abi.
  Qed.

  (** Each symbol of a unit that the program defines has a definition in some
      unit that is above it. *)
  Lemma link_check_definition tu n o :
    tu ∈ tus -> tu.(symbols) !! n = Some o -> program_defines tus n = true ->
    exists tu' o', tu' ∈ tus /\ tu'.(symbols) !! n = Some o' /\
      ObjValue_is_definition o' = true /\ ObjValue_ler o o'.
  Proof using Hok.
    move=> Htu Hn.
    have [o' [Hp Hle]] :=
      proj1 (sub_module_mismatch.table_mismatches_nil_iff _ _ _) (link_check_symbols tu Htu) n o Hn.
    rewrite /program_defines /defines_symbol /= Hp => Hd.
    have [tu' [Htu' Hn']] := program_symbols_lookup tus n o' Hp.
    exists tu', o'. by split_and!.
  Qed.

  (** The units agree on the types they share. *)
  Lemma link_check_types_compat tu1 tu2 gn gd1 gd2 :
    tu1 ∈ tus -> tu2 ∈ tus ->
    tu1.(types) !! gn = Some gd1 -> tu2.(types) !! gn = Some gd2 ->
    GlobDecl_compat gd1 gd2.
  Proof using Hok.
    move=> H1 H2. apply: sub_modules_agree_globdecl; exact: link_check_sub_module.
  Qed.
End link_compatible.
