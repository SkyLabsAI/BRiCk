From stdpp Require Import fin_maps.
Require Import skylabs.lang.cpp.syntax.
Require spec_resolution_17_cpp.

Definition copy_ctor (n : name) : obj_name :=
  Nscoped n (Nctor ((Tref (Tconst (Tnamed n))) :: nil)).
Definition X1 : name := Nglobal (Nid "X1").
Definition X2 : name := Nglobal (Nid "X2").

Definition has_ctor_body (tu : translation_unit) (n : obj_name) : bool :=
  match tu.(symbols) !! n with
  | Some (Oconstructor c) =>
    match c.(c_body) with
    | Some (CompilerProvided _ | UserDefined _) => true
    | _ => false
    end
  | _ => false
  end.

Example X1_copy_has_no_body :
  has_ctor_body spec_resolution_17_cpp.source (copy_ctor X1) = false :=
  ltac:(vm_compute; reflexivity).
Example X2_copy_has_no_body :
  has_ctor_body spec_resolution_17_cpp.source (copy_ctor X2) = false :=
  ltac:(vm_compute; reflexivity).
