(* Copyright (c) 2026 SkyLabs AI, Inc. *)
Require Export Stdlib.Numbers.Cyclic.Int63.PrimInt63.
Require Import skylabs.prelude.base.
Require Import skylabs.prelude.avl.
Require Import skylabs.lang.cpp.syntax.core.
Require Import skylabs.lang.cpp.syntax.translation_unit.
Require Import skylabs.lang.cpp.syntax.namemap.
Require Import skylabs.lang.cpp.syntax.mcore.
Require Import skylabs.lang.cpp.syntax.abi.

#[local] Set Primitive Projections.

(** The index belongs to the table emitted alongside this TU, never to the
    semantic identity of a name. The two positions can differ for macros. *)
Record location : Set := {
  file : PrimInt63.int;
  byte : PrimInt63.int;
  line : PrimInt63.int;
  column : PrimInt63.int;
}.
Record locations : Set := {
  file_loc : location;
  spelling_loc : location;
}.
Definition dummy_location :=
  let invalid := 9223372036854775807%uint63 in
  Build_location invalid invalid invalid invalid.
Definition dummy_locations := Build_locations dummy_location dummy_location.

(** Primitive projections are essential: [vm_compute] reifies under lambdas.
    Ordinary projections would produce a seven-way destructuring match at
    every annotation. Static and template declarations share the same AST. *)
Record Ls : Set := {
  ELocInfo : PrimInt63.int -> Expr -> Expr;
  SLocInfo : PrimInt63.int -> Stmt -> Stmt;
  DLocInfo : PrimInt63.int -> VarDecl -> VarDecl;
  BLocInfo : PrimInt63.int -> BindingDecl -> BindingDecl;
  NLocInfo : PrimInt63.int -> name -> name;
  ANLocInfo : PrimInt63.int -> atomic_name -> atomic_name;
  ALocInfo : PrimInt63.int -> temp_arg -> temp_arg;
}.
Definition no_locations : Ls := {|
  ELocInfo := fun _ e => e; SLocInfo := fun _ s => s;
  DLocInfo := fun _ d => d; BLocInfo := fun _ b => b;
  NLocInfo := fun _ n => n; ANLocInfo := fun _ n => n;
  ALocInfo := fun _ a => a
|}.

Module Located.
  Definition wrap (A : Set) : Set := Ls -> A.
  Definition pure {A : Set} (x : A) : wrap A := fun _ => x.
  Definition erase {A : Set} (x : wrap A) : A := x no_locations.

  Record t : Type := make {
    symbols : NM.t (wrap ObjValue);
    types : NM.t (wrap GlobDecl);
    aliases : alias_table.t;
    asserts : list StaticAssert;
    abi : abi.t;
    dropped : list name;
    msymbols : TM.t (wrap (template MObjValue));
    mtypes : TM.t (wrap (template MGlobDecl));
    maliases : Malias_table;
    minstances : Minstance_table
  }.
  Definition result : Type := t.
  Definition finish (s : NM.t (wrap ObjValue)) (ts : NM.t (wrap GlobDecl))
      (a : alias_table.t) (checks : list StaticAssert) (info : abi.t)
      (dropped : list name) : result :=
    make s ts a checks info dropped ∅ ∅ ∅ ∅.

  (** [NM.map]'s ordering proof refers to the original, annotated tree.
      Reifying that proof would normalize template smart constructors on
      abstract projections again. Canonicalize only the proof, not the
      computational projection: kernel lookups should follow a single path. *)
  Definition close_map {A : Set} (m : NM.t (wrap A)) : NM.t A :=
    let closed := NM.map (@erase A) m in
    let tree := NM.this closed in
    {| NM.this := tree;
       NM.is_bst :=
         match NM.check_canon None None tree as b
           return (b -> NM.Raw.bst tree) -> NM.Raw.bst tree with
         | true => fun pf => pf I
         | false => fun _ => NM.is_bst closed
         end (NM.check_canon_ok tree) |}.

  (** Compatibility view. Keep this outside the initial VM computation;
      clients needing one entry can instead erase just that lookup. *)
  Definition close (tu : result) : translation_unit :=
    makeTranslationUnit (close_map tu.(symbols)) (close_map tu.(types))
      tu.(aliases) [] tu.(asserts) tu.(abi)
      (close_map tu.(msymbols)) (close_map tu.(mtypes))
      tu.(maliases) tu.(minstances) tu.(dropped).
End Located.
