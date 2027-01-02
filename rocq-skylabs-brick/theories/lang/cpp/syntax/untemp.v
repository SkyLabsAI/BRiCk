(*
 * Copyright (c) 2024 BlueRock Security, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)
Require Import skylabs.prelude.error.
Require Import skylabs.lang.cpp.syntax.prelude.
Require Import skylabs.lang.cpp.syntax.core.
Require Import skylabs.lang.cpp.syntax.templates.
Require Import skylabs.lang.cpp.syntax.mtraverse.
Import UPoly.

(** * Converting untemplated code between [lang.temp] and [lang.cpp] *)

Module Import internal.
  Import MTraverse.

  #[local] Notation M := (trace.M Error.t).

  mlock Definition Not_representable : Error.t := inhabitant.

  Section convert.
    Definition handle_type : type_handler M := {|
      handle_Tparam _ := mthrow Not_representable;
      handle_Tresult_param _ := mthrow Not_representable;
      handle_Tresult_global _ _ := mthrow Not_representable;
      handle_Tresult_unop _ _ _ := mthrow Not_representable;
      handle_Tresult_binop _ _ _ _ _ := mthrow Not_representable;
      handle_Tresult_call _ _ _ _ := mthrow Not_representable;
      handle_Tresult_member_call _ _ _ _ _ _ := mthrow Not_representable;
      handle_Tresult_parenlist _ _ _ _ := mthrow Not_representable;
      handle_Tresult_member _ _ _ _ := mthrow Not_representable;
      handle_Tnamed _ n := Tnamed <$> n ();
      handle_Tref _ t := Tref <$> t ();
      handle_Trv_ref _ t := Trv_ref <$> t ();
      handle_Tqualified cv _ t := Tqualified cv <$> t ();
    |}.

    Definition handle_expr : expr_handler M := {|
      handle_Eparam _ := mthrow Not_representable;
      handle_Eunresolved_global _ _ := mthrow Not_representable;
      handle_Eunresolved_sizeof_pack _ _ _ := mthrow Not_representable;
      handle_Eunresolved_unop _ _ _ := mthrow Not_representable;
      handle_Eunresolved_binop _ _ _ _ _ := mthrow Not_representable;
      handle_Eunresolved_call _ _ _ _ := mthrow Not_representable;
      handle_Eunresolved_member_call _ _ _ _ _ _ := mthrow Not_representable;
      handle_Eunresolved_parenlist _ _ _ _ := mthrow Not_representable;
      handle_Eunresolved_initlist _ _ _ _ := mthrow Not_representable;
      handle_Eunresolved_member _ _ _ _ := mthrow Not_representable;
      handle_expr_type := id;
      handle_Eunresolved_cast _ _ _ _ := mthrow Not_representable;
      handle_unresolved_init _ mt me :=
        match me with
        | None => (fun t => (t, None)) <$> mt ()
        | Some e => pair <$> mt () <*> (Some <$> e.2 ())
        end
    |}.
  End convert.
End internal.

(* A template signature belongs to the template even in a concrete instance. *)
#[local] Notation USE f :=
  (f id (fun n t => Trealigned n <$> t) true (fun _ => mthrow Not_representable)
    handle_type handle_expr) (only parsing).

Definition untempN := USE MTraverse.WithAlignment.traverseN.
Definition untempT := USE MTraverse.WithAlignment.traverseT.
Definition untempE := USE MTraverse.WithAlignment.traverseE.
Definition untempTA := USE MTraverse.WithAlignment.traverseTA.
Definition untempTP := temp_param.traverse untempT.
Definition untempGD := MTraverse.traverseGD (USE MTraverse.WithAlignment.mk_core_traversal).
Definition untempOV := MTraverse.traverseOV (USE MTraverse.WithAlignment.mk_core_traversal).

Definition totempN := USE MTraverse.WithAlignment.traverseN.
Definition totempT := USE MTraverse.WithAlignment.traverseT.
Definition totempE := USE MTraverse.WithAlignment.traverseE.
Definition totempTA := USE MTraverse.WithAlignment.traverseTA.
Definition totempTP := temp_param.traverse totempT.
Definition totempGD := MTraverse.traverseGD (USE MTraverse.WithAlignment.mk_core_traversal).
Definition totempOV := MTraverse.traverseOV (USE MTraverse.WithAlignment.mk_core_traversal).
