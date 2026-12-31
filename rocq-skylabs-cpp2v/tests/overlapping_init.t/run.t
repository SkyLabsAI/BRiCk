When a class prvalue initializes a base class subobject, a
`[[no_unique_address]]` member, or the object in a delegating constructor, Clang
and GCC can make different copies of the class (CWG 2403). cpp2v prints the AST of
Clang, with `Eoverlapping_init` around such a prvalue if GCC 12 to 15 make a
different choice.

  $ cpp2v_command --check-types --no-sharing -o test_cpp.v test.cpp -- -std=c++20
  $ rocq c $CHECK_CPP2V_ROCQC_ARGS -Q . test test_cpp.v

The script prints each name in `test.cpp` whose number of marks is wrong. The
class `ADefault` has the other two, in its default member initializer and in its
default constructor:
  $ awk -f marks.awk test_cpp.v
  35 marked, 26 plain, 2 other nodes

The choice of the compilers does not depend on the version of C++ after C++17:
  $ cpp2v_command --no-sharing -o test_23_cpp.v test.cpp -- -std=c++23
  $ awk -f marks.awk test_23_cpp.v
  35 marked, 26 plain, 2 other nodes
