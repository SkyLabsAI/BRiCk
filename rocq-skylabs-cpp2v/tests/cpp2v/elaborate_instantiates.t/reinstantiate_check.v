From stdpp Require Import fin_maps.
Require Import skylabs.lang.cpp.syntax.
Require reinstantiate_17_cpp.

Definition copy_ctor (n : name) : obj_name :=
  Nscoped n (Nctor ((Tref (Tconst (Tnamed n))) :: nil)).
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

Definition ctor_body (tu : translation_unit) (n : obj_name) :=
  match tu.(symbols) !! n with
  | Some (Oconstructor c) => Some c.(c_body)
  | _ => None
  end.

(** The definition of [X]'s copy constructor is ill-formed: no body, and not
    [Defaulted]. *)
Example X_copy_has_no_body :
  ctor_body reinstantiate_17_cpp.source (copy_ctor X) = Some None :=
  ltac:(vm_compute; reflexivity).
(** cpp2v defined [Y]'s copy constructor, and the program does not use it.
    BRiCk computes the initializer list of clang for it, so cpp2v prints
    [Defaulted]. *)
Example Y_copy_is_defaulted :
  ctor_body reinstantiate_17_cpp.source (copy_ctor Y) = Some (Some Defaulted) :=
  ltac:(vm_compute; reflexivity).
Example G_int_copy_has_body :
  has_ctor_body reinstantiate_17_cpp.source (copy_ctor G_int) = true :=
  ltac:(vm_compute; reflexivity).
