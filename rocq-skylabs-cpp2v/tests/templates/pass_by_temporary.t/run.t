A class template names a constructor that could copy its specializations. For an
implicit constructor, cpp2v must not ask Clang whether it is deleted: Clang
computes that only for a class that is not dependent.
  $ cpp2v -v -check-types -o test_cpp.v --templates templates.v test.cpp -- -std=c++20
  $ tr -s ' \n' ' ' < templates.v | grep -o 'Nid "[A-Za-z]*"[^"]*"T")) :: nil)) Nctor) function_qualifiers.N Ar_Definite ((T[a-z_]*ref' | sort -u
  Nid "CopyOnly")) ((Atype (Tparam "T")) :: nil)) Nctor) function_qualifiers.N Ar_Definite ((Tref
  Nid "Implicit")) ((Atype (Tparam "T")) :: nil)) Nctor) function_qualifiers.N Ar_Definite ((Trv_ref
  $ rocq c -w -notation-overridden -w -notation-incompatible-prefix templates.v
