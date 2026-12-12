Require Import skylabs.lang.cpp.parser.
Require Import skylabs.lang.cpp.parser.located.
Require test.nodes.
Require test.plain.

(* The syntax without wrappers must be convertible to the plain output. Compare
   the trees, not the AVL proof terms: the proof terms change with the
   construction of the maps. *)
Example same_symbols : NM.this nodes.source.(symbols) = NM.this plain.source.(symbols).
Proof. reflexivity. Qed.
Example same_types : NM.this nodes.source.(types) = NM.this plain.source.(types).
Proof. reflexivity. Qed.
Example same_msymbols : TM.this nodes.source.(msymbols) = TM.this plain.source.(msymbols).
Proof. reflexivity. Qed.
Example same_mtypes : TM.this nodes.source.(mtypes) = TM.this plain.source.(mtypes).
Proof. reflexivity. Qed.

(* A reduction of the full translation unit also reifies the order proofs of the
   maps. These proofs must not contain an abstract dependent call. *)
Example same_tu : nodes.source = plain.source.
Proof. vm_compute; reflexivity. Qed.

(* The builder compares duplicates after erasure, but the value that it keeps
   has its own location. The builder also removes self aliases after erasure. *)
Definition alias (i : PrimInt63.int) (L : Ls) : GlobDecl :=
  Gtypedef (Tnamed (NLocInfo L i "target"%cpp_name)).
Definition duplicates := Eval vm_compute in
  LocatedStatic.decls (PArray.of_list LocatedStatic._skip
    [LocatedStatic.Ltype "alias"%cpp_name (alias 1%uint63);
     LocatedStatic.Ltype "alias"%cpp_name (alias 2%uint63);
     LocatedStatic.Ltype "target"%cpp_name (alias 3%uint63)]) abi.abi_default.
Example same_alias : duplicates.2 = [] /\
    duplicates.1.(Located.types) !! "alias"%cpp_name = Some (alias 2%uint63) /\
    duplicates.1.(Located.types) !! "target"%cpp_name = None.
Proof. repeat split. Qed.

(* Select one entry and do not normalize the full translation unit. Keep L
   abstract, thus Ltac2 can examine the projection after the VM reifies the
   entry. *)
Definition body (L : Ls) : option Stmt :=
  match nodes.located__source.(Located.symbols) !! "ordinary_location(int)"%cpp_name with
  | Some entry =>
      match entry L with
      | Ofunction f => match f.(f_body) with Some (Impl s) => Some s | _ => None end
      | _ => None
      end
  | None => None
  end.

Require Import Ltac2.Ltac2.
Require Import skylabs.lang.cpp.syntax.locations_ltac2.
Section Test.
  Variable handlers : Ls.
  Goal True.
  Proof.
    match SourceLocation.for_source 'plain.source with
    | None => ()
    | Some _ => Control.throw Assertion_failure
    end;
    let (tu, files, rows) := Option.get (SourceLocation.for_source 'nodes.source) in
    if Constr.equal tu 'nodes.located__source then () else Control.throw Assertion_failure;
    let b := Std.eval_vm None '(body handlers) in
    lazy_match! b with
    | Some ?s =>
        match SourceLocation.split s with
        | Some data =>
            let (i, _) := data in
            let (site, _) := SourceLocation.resolve files rows i in
            let (filename, pos) := site in
            if Constr.equal filename '"fixture.cpp"%pstring then () else Control.throw Assertion_failure;
            let n := Std.eval_vm None '(line $pos) in
            if Constr.equal n '17%uint63 then exact I else Control.throw Assertion_failure
        | None => Control.throw Assertion_failure
        end
    | _ => Control.throw Assertion_failure
    end.
  Qed.
End Test.
