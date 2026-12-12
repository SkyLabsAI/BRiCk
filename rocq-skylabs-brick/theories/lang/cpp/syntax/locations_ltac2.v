(* Copyright (c) 2026 SkyLabs AI, Inc. *)
Require Import Ltac2.Ltac2.
Require Import Stdlib.Array.PArray.
Require Export skylabs.lang.cpp.syntax.locations.

Module SourceLocation.
  (** Find the three companions of a generated [source] (or a named
      [cpp.prog] quotation) without unfolding the semantic translation unit.
      Use the absolute module path: two imported TUs may both use index 0. *)
  Ltac2 for_source (source : constr) : (constr * constr * constr) option :=
    match Constr.Unsafe.kind source with
    | Constr.Unsafe.Constant c _ =>
        let path := Env.path (Std.ConstRef c) in
        let name := Ident.to_string (List.last path) in
        let parent := List.removelast path in
        let companion := fun prefix =>
          let id := Option.get (Ident.of_string (String.concat "" [prefix; name])) in
          Env.get (List.append parent [id]) in
        let refs := (companion "located__", companion "file_names__", companion "loc_table__") in
        match refs with
        | (Some tu, Some files, Some rows) =>
            Some (Env.instantiate tu, Env.instantiate files, Env.instantiate rows)
        | _ => None
        end
    | _ => None
    end.

  (** Inspect one node syntactically. In particular do not reduce its
      children: template smart constructors may inspect annotated operands.
      The second component retains all inner annotations. *)
  Ltac2 split (node : constr) : (constr * constr) option :=
    lazy_match! node with
    | ELocInfo _ ?i ?x => Some (i, x)
    | SLocInfo _ ?i ?x => Some (i, x)
    | DLocInfo _ ?i ?x => Some (i, x)
    | BLocInfo _ ?i ?x => Some (i, x)
    | NLocInfo _ ?i ?x => Some (i, x)
    | ANLocInfo _ ?i ?x => Some (i, x)
    | ALocInfo _ ?i ?x => Some (i, x)
    | _ => None
    end.

  (** Returns [(filename, location)] for Clang's file and spelling sites,
      respectively. Both arrays must come from the same output as the node. *)
  Ltac2 resolve (files : constr) (rows : constr) (index : constr) :=
    let row := Std.eval_vm None '(PArray.get $rows $index) in
    let point := fun p =>
      let filename := Std.eval_vm None '(PArray.get $files (file $p)) in
      (filename, p) in
    (point (Std.eval_vm None '(file_loc $row)),
     point (Std.eval_vm None '(spelling_loc $row))).
End SourceLocation.
