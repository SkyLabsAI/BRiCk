cpp2v declares and defines the special members of closure types and of local
classes: in function bodies (also of member functions, friend functions and
function template specializations), in default arguments and in default
member initializers. The implementation can copy a closure that is passed or
returned by value through a temporary ([class.temporary]/3), and the copy
calls the move constructor of the closure type. The file type-checks in C++17
and C++20.

  $ check_cpp2v_versions test.cpp 17 20
  cpp2v -v -check-types -o test_17_cpp.v test.cpp -- -std=c++17 2>&1 | sed 's/^ *[0-9]* | //'
  rocq c -w -notation-overridden -w -notation-incompatible-prefix test_17_cpp.v
  cpp2v -v -check-types -o test_20_cpp.v test.cpp -- -std=c++20 2>&1 | sed 's/^ *[0-9]* | //'
  rocq c -w -notation-overridden -w -notation-incompatible-prefix test_20_cpp.v

The only constructors without a body are the user-declared constructors that
the file does not define. Each special member of a closure type or of a local
class has a body, unless it is deleted (then cpp2v does not print it).

  $ awk -f nobody.awk test_17_cpp.v test_17_cpp.v
  #[local] Definition n1 : name := (Nfunction (Nscoped (Nglobal (Nid "NC")) Nctor) function_qualifiers.N Ar_Definite nil).
  #[local] Definition n3 : name := (Nfunction (Nscoped n2 Nctor) function_qualifiers.N Ar_Definite ((Trv_ref (Tnamed n2)) :: nil)).
  #[local] Definition n4 : name := (Nfunction (Nscoped (Nglobal (Nid "NM")) Nctor) function_qualifiers.N Ar_Definite nil).
  $ awk -f nobody.awk test_20_cpp.v test_20_cpp.v
  #[local] Definition n1 : name := (Nfunction (Nscoped (Nglobal (Nid "NC")) Nctor) function_qualifiers.N Ar_Definite nil).
  #[local] Definition n3 : name := (Nfunction (Nscoped n2 Nctor) function_qualifiers.N Ar_Definite ((Trv_ref (Tnamed n2)) :: nil)).
  #[local] Definition n4 : name := (Nfunction (Nscoped (Nglobal (Nid "NM")) Nctor) function_qualifiers.N Ar_Definite nil).

In C++20, a closure type without captures also has a default constructor
([expr.prim.lambda.closure]/13).

  $ grep -c '(Dconstructor' test_17_cpp.v test_20_cpp.v
  test_17_cpp.v:85
  test_20_cpp.v:90

In the call operator, [this] is the captured [this] ([Ecapture_this]). In the
other members of the closure type, [this] is the closure object.

  $ grep -c 'Ecapture_this' test_17_cpp.v
  2

The only unsupported expression is the fold expression in pk.

  $ grep -o 'Eunsupported "[^"]*"' test_17_cpp.v test_20_cpp.v
  test_17_cpp.v:Eunsupported "CXXFoldExpr"
  test_20_cpp.v:Eunsupported "CXXFoldExpr"
