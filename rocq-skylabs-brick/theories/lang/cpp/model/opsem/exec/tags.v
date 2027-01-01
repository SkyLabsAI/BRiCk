(*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)

(** * Names of the constructors of the AST and of the configurations

Claude (an AI model of Anthropic) wrote this file.

The runner ([run.v]) uses these names to say where the machine stops. Each
function gives the name of the head constructor of its argument. The tactic
[ctor_tag] reads the names from the definition of the type. Thus a new
constructor needs no change here. *)

Require Import skylabs.lang.cpp.syntax.
Require Import skylabs.lang.cpp.model.opsem.machine.
From Ltac2 Require Ltac2 Pstring.

Module tactic.
  Import Ltac2.Ltac2.

  (** The names of the constructors of the inductive type [t], in order, as
      strings of the type [PrimString.string]. *)
  Ltac2 rec ctor_names (t : constr) : constr list :=
    match Constr.Unsafe.kind t with
    | Constr.Unsafe.Ind ind _ =>
        let d := Ind.data ind in
        List.init (Ind.nconstructors d) (fun i =>
          let path := Env.path (Std.ConstructRef (Ind.get_constructor d i)) in
          let s := Ident.to_string (List.last path) in
          Constr.Unsafe.make (Constr.Unsafe.String (Option.get (Ltac2.Pstring.of_string s))))
    | Constr.Unsafe.App f _ => ctor_names f
    | _ => Control.throw (Invalid_argument (Some (Message.of_string "ctor_names: not an inductive type")))
    end.

  (** The goal is [PrimString.string]. The result is the name of the head
      constructor of the hypothesis [x]. *)
  Ltac2 ctor_tag (x : ident) : unit :=
    let t := Constr.type (Control.hyp x) in
    let names := ctor_names (eval hnf in $t) in
    let h := Control.hyp x in
    destruct $h;
    Control.dispatch (List.map (fun c () => exact $c) names).
End tactic.

Ltac ctor_tag := ltac2:(tactic.ctor_tag @x).

Definition expr_tag (x : Expr) : PrimString.string.
Proof. ctor_tag. Defined.

Definition stmt_tag (x : Stmt) : PrimString.string.
Proof. ctor_tag. Defined.

Definition cast_tag (x : Cast) : PrimString.string.
Proof. ctor_tag. Defined.

Definition type_tag (x : type) : PrimString.string.
Proof. ctor_tag. Defined.

Definition vardecl_tag (x : VarDecl) : PrimString.string.
Proof. ctor_tag. Defined.

Definition focus_tag (x : focus) : PrimString.string.
Proof. ctor_tag. Defined.

Definition frame_tag (x : frame) : PrimString.string.
Proof. ctor_tag. Defined.
