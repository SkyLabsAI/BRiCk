From stdpp Require Import fin_maps.
Require Import skylabs.lang.cpp.syntax.
Require spec_resolution_17_cpp.

Definition copy_ctor (n : name) : obj_name :=
  Nfunction (Nscoped n Nctor) (signature.plain ((Tref (Tconst (Tnamed n))) :: nil)).
Definition X1 : name := Nglobal (Nid "X1").
Definition X2 : name := Nglobal (Nid "X2").

(** [n] is a constructor with no body. [Some Defaulted] is not accepted:
    it claims the definition that clang makes. *)
Definition no_ctor_body (tu : translation_unit) (n : obj_name) : bool :=
  match tu.(symbols) !! n with
  | Some (Oconstructor c) => if c.(c_body) is None then true else false
  | _ => false
  end.

Example X1_copy_has_no_body :
  no_ctor_body spec_resolution_17_cpp.source (copy_ctor X1) = true :=
  ltac:(vm_compute; reflexivity).
Example X2_copy_has_no_body :
  no_ctor_body spec_resolution_17_cpp.source (copy_ctor X2) = true :=
  ltac:(vm_compute; reflexivity).
