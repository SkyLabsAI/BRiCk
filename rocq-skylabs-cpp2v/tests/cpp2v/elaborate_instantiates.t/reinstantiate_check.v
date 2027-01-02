From stdpp Require Import fin_maps.
Require Import skylabs.lang.cpp.syntax.
Require reinstantiate_17_cpp.

Definition copy_ctor (n : name) : obj_name :=
  Nfunction (Nscoped n Nctor) (signature.plain ((Tref (Tconst (Tnamed n))) :: nil)).
Definition G_int : name := Ninst (Nglobal (Nid "G")) (Atype Tint :: nil).
Definition X : name := Nglobal (Nid "X").
Definition Y : name := Nglobal (Nid "Y").

Definition has_ctor_body (tu : translation_unit) (n : obj_name) : bool :=
  match tu.(symbols) !! n with
  | Some (Oconstructor c) =>
    match c.(c_body) with
    | Some (CompilerProvided _ | UserDefined _) => true
    | _ => false
    end
  | _ => false
  end.

Example X_copy_has_no_body :
  has_ctor_body reinstantiate_17_cpp.source (copy_ctor X) = false :=
  ltac:(vm_compute; reflexivity).
Example Y_copy_has_body :
  has_ctor_body reinstantiate_17_cpp.source (copy_ctor Y) = true :=
  ltac:(vm_compute; reflexivity).
Example G_int_copy_has_body :
  has_ctor_body reinstantiate_17_cpp.source (copy_ctor G_int) = true :=
  ltac:(vm_compute; reflexivity).
