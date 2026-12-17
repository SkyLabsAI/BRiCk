(* Copyright (c) 2026 SkyLabs AI, Inc. *)
Require Export Stdlib.Numbers.Cyclic.Int63.PrimInt63.
Require Stdlib.Array.PArray.
Require Stdlib.Strings.PrimString.
Require Import skylabs.prelude.base.
Require Import skylabs.prelude.avl.
Require Import skylabs.lang.cpp.syntax.core.
Require Import skylabs.lang.cpp.syntax.translation_unit.
Require Import skylabs.lang.cpp.syntax.namemap.
Require Import skylabs.lang.cpp.syntax.mcore.
Require Import skylabs.lang.cpp.syntax.abi.

#[local] Set Primitive Projections.

(** A source position. [file] is an index into the file-name table of the same
    cpp2v output. *)
Record location : Set := {
  file : PrimInt63.int;
  byte : PrimInt63.int;
  line : PrimInt63.int;
  column : PrimInt63.int;
}.
(** The two positions of one annotated node. [file_loc] is the file location
    of Clang. [spelling_loc] is the spelling location of Clang. They are
    different for a node that comes from a macro. An annotation refers to a
    value of this type by its index in the location table of the same cpp2v
    output. The index is not a part of the identity of a name. *)
Record locations : Set := {
  file_loc : location;
  spelling_loc : location;
}.
Definition dummy_location :=
  let invalid := 9223372036854775807%uint63 in
  Build_location invalid invalid invalid invalid.
Definition dummy_locations := Build_locations dummy_location dummy_location.

(** The handlers for location information. There is one handler for each sort of
    annotated node. The first argument of a handler is the index of the node in
    the location table of the same cpp2v output. The second argument is the
    node. *)
(* The projections must be primitive. [vm_compute] reifies terms below a
   lambda. An ordinary projection becomes a match with seven binders at each
   annotation. *)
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

  (** [close_map m] removes the locations from the values of [m]. The order
      proof of [NM.map] refers to the annotated tree. If the VM reifies that
      proof, it normalizes template smart constructors on abstract projections
      again. Thus [close_map] replaces only the proof with a canonical proof.
      The tree stays the same, because kernel lookups must follow one path. *)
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

  (** [close tu] gives the translation unit without locations. Do not use it in
      the first VM computation. A client that uses only one entry can apply
      [erase] to that entry. *)
  Definition close (tu : result) : translation_unit :=
    makeTranslationUnit (close_map tu.(symbols)) (close_map tu.(types))
      tu.(aliases) [] tu.(asserts) tu.(abi)
      (close_map tu.(msymbols)) (close_map tu.(mtypes))
      tu.(maliases) tu.(minstances) tu.(dropped).

  (** [close_with tu files rows] is [close tu]. [files] is the file-name table
      of [tu]. [rows] is the location table of [tu]. cpp2v defines a unit in
      the located format as an application of [close_with] and does not
      reduce it. Thus a tactic can unfold the unit and read the located unit
      and the two tables. *)
  Definition close_with (tu : result) (files : PArray.array PrimString.string)
      (rows : PArray.array locations) : translation_unit :=
    close tu.
End Located.
