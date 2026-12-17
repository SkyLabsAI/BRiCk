(* Copyright (c) 2026 SkyLabs AI, Inc. *)
Require Import Ltac2.Ltac2.
Require Import Stdlib.Array.PArray.
Require Export skylabs.lang.cpp.syntax.locations.

Module SourceLocation.
  (** [unfold_head c source] unfolds the constant [c] at the head of [source].
      It does no other reduction. [Std.eval_unfold] is not applicable here: it
      normalizes the body of the constant, and thus makes a copy of a large
      unit. *)
  Ltac2 unfold_head (c : constant) (source : constr) : constr :=
    Std.eval_lazy {
      Std.rStrength := Std.Head; Std.rBeta := false; Std.rMatch := false;
      Std.rFix := false; Std.rCofix := false; Std.rZeta := false;
      Std.rDelta := false; Std.rConst := [Std.ConstRef c] } source.

  (** [for_source source] gives the located translation unit, the file-name
      table and the location table of [source]. It unfolds the constant at
      the head of [source] until the term is an application of
      [Located.close_with]. It also removes a cast or a [let] at the head. It
      does not reduce other terms, and it does not use the imports of the
      current file. The result is [None] if it finds no such application. *)
  Ltac2 rec for_source (source : constr) : (constr * constr * constr) option :=
    lazy_match! source with
    | Located.close_with ?tu ?files ?rows => Some (tu, files, rows)
    | _ =>
        match Constr.Unsafe.kind source with
        | Constr.Unsafe.Cast c _ _ => for_source c
        | Constr.Unsafe.LetIn _ value body =>
            for_source (Constr.Unsafe.substnl [value] 0 body)
        | Constr.Unsafe.Constant c _ =>
            match Control.case (fun () => unfold_head c source) with
            | Val (body, _) =>
                if Constr.equal body source then None else for_source body
            | Err _ => None
            end
        | _ => None
        end
    end.

  (** [split node] gives the index and the inner term of an annotated node. The
      match is syntactic. It does not reduce the children, because a template
      smart constructor can match on annotated operands. The inner term keeps
      all its annotations. *)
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

  (** [resolve files rows index] gives one pair [(filename, location)] for the
      file position and one for the spelling position. [files] and [rows] must
      come from the same cpp2v output as the node. *)
  Ltac2 resolve (files : constr) (rows : constr) (index : constr) :=
    let row := Std.eval_vm None '(PArray.get $rows $index) in
    let point := fun p =>
      let filename := Std.eval_vm None '(PArray.get $files (file $p)) in
      (filename, p) in
    (point (Std.eval_vm None '(file_loc $row)),
     point (Std.eval_vm None '(spelling_loc $row))).
End SourceLocation.
