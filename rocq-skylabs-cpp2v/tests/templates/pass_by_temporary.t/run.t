A class template names a constructor that could copy its specializations. For an
implicit constructor, cpp2v must not ask Clang whether it is deleted: Clang
computes that only for a class that is not dependent.
  $ cpp2v -v -check-types -o test_cpp.v --templates templates.v test.cpp -- -std=c++20
  $ grep -E ' : Mname := |Some \(Nfunction .* Nctor' templates.v | sed 's/^ *//'
  #[local] Definition n1 : Mname := (Ninst (Nglobal (Nid "Implicit")) ((Atype (Tparam "T")) :: nil)).
  #[local] Definition n2 : Mname := (Ninst (Nglobal (Nid "CopyOnly")) ((Atype (Tparam "T")) :: nil)).
  (Some (Nfunction (Nscoped n1 Nctor) function_qualifiers.N Ar_Definite ((Trv_ref (Tnamed n1)) :: nil))) None
  (Some (Nfunction (Nscoped n2 Nctor) function_qualifiers.N Ar_Definite ((Tref (Qconst (Tnamed n2))) :: nil))) None
  $ rocq c -w -notation-overridden -w -notation-incompatible-prefix templates.v
