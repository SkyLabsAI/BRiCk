From stdpp Require Import fin_maps.
Require Import skylabs.lang.cpp.syntax.
Require pimpl_17_cpp.

Definition Impl : type := Tnamed (Nglobal (Nid "Impl")).
Definition D_Impl : name := Ninst (Nglobal (Nid "D")) (Atype Impl :: nil).
Definition D_call : obj_name :=
  Nfunction (Nscoped D_Impl (Nop OOCall)) (signature.qual function_qualifiers.Nc (Tptr Impl :: nil)).

Definition has_method_body (tu : translation_unit) (n : obj_name) : bool :=
  match tu.(symbols) !! n with
  | Some (Omethod m) => if m.(m_body) is Some _ then true else false
  | _ => false
  end.

Example D_call_has_body : has_method_body pimpl_17_cpp.source D_call = true :=
  ltac:(vm_compute; reflexivity).
