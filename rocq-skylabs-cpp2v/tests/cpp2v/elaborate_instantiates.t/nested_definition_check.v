From stdpp Require Import fin_maps.
Require Import skylabs.lang.cpp.syntax.
Require nested_definition_17_cpp.

Definition copy_ctor (n : name) : obj_name :=
  Nfunction (Nscoped n Nctor) (signature.plain ((Tref (Tconst (Tnamed n))) :: nil)).
Definition X : name := Nglobal (Nid "X").
Definition Y : name := Nglobal (Nid "Y").

(** [n] is a constructor with no body. [Some Defaulted] is not accepted:
    it claims the definition that clang makes. *)
Definition no_ctor_body (tu : translation_unit) (n : obj_name) : bool :=
  match tu.(symbols) !! n with
  | Some (Oconstructor c) => if c.(c_body) is None then true else false
  | _ => false
  end.

Example X_copy_has_no_body :
  no_ctor_body nested_definition_17_cpp.source (copy_ctor X) = true :=
  ltac:(vm_compute; reflexivity).
Example Y_copy_has_no_body :
  no_ctor_body nested_definition_17_cpp.source (copy_ctor Y) = true :=
  ltac:(vm_compute; reflexivity).
