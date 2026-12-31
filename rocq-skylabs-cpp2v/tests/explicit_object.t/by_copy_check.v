Require Import skylabs.lang.cpp.semantics.
Require test.by_copy_cpp.

(** A member of a captured [*this] is a member of the copy in the object
    parameter. *)
Example body :
  (if by_copy_cpp.source.(symbols) !!
        "S::by_copy()::@0::operator()<S::by_copy()::@0&>(this S::by_copy()::@0&)"%cpp_name
      is Some (Ofunction f) then f.(f_body) else None) =
  Some (Impl (Sseq [Sreturn (Some (Ecast Cl2r
    (Emember true
      (Eaddrof (Emember false (Evar "self" "S::by_copy()::@0&") (Nid ".this") false "S"))
      (Nid "m") false "int")))])).
Proof. vm_compute. reflexivity. Qed.
