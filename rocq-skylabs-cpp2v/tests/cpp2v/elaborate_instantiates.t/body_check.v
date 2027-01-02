From stdpp Require Import fin_maps.
Require Import skylabs.lang.cpp.syntax.
Require body_17_cpp.

Definition X_name : name := Nglobal (Nid "X").
Definition X_copy : obj_name :=
  Nfunction (Nscoped X_name Nctor) (signature.plain ((Tref (Tconst (Tnamed X_name))) :: nil)).

Definition ctor_body (tu : translation_unit) (n : obj_name) :=
  match tu.(symbols) !! n with
  | Some (Oconstructor c) => Some c.(c_body)
  | _ => None
  end.

(* The definition of [X(const X&)] is ill-formed, so it has no body:
   [Defaulted] would have the meaning of that definition. *)
Example X_copy_is_not_generated :
  ctor_body body_17_cpp.source X_copy = Some None :=
  ltac:(vm_compute; reflexivity).

Definition W_int : name := Ninst (Nglobal (Nid "W")) (Atype Tint :: nil).
Definition W_int_copy : obj_name :=
  Nfunction (Nscoped W_int Nctor) (signature.plain ((Tref (Tconst (Tnamed W_int))) :: nil)).

Example W_int_copy_is_not_instantiated :
  ctor_body body_17_cpp.source W_int_copy = Some None :=
  ltac:(vm_compute; reflexivity).
