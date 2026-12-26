cpp2v prints each temporary that a declaration keeps alive as an
Eextended_temp, whatever its place in the initializer and whatever the storage
duration of the declaration. The generated files are well typed.

  $ export CRAM_CXXFLAGS=-w
  $ check_cpp2v_templates_versions test.cpp 20
  cpp2v -v -check-types -o test_20_cpp.v --templates test_20_cpp_templates.v test.cpp -- -std=c++20 -w 2>&1 | sed 's/^ *[0-9]* | //'
  rocq c -w -notation-overridden -w -notation-incompatible-prefix test_20_cpp_templates.v
  rocq c -w -notation-overridden -w -notation-incompatible-prefix test_20_cpp.v
  $ check_cpp2v_versions test.cpp 17 23
  cpp2v -v -check-types -o test_17_cpp.v test.cpp -- -std=c++17 -w 2>&1 | sed 's/^ *[0-9]* | //'
  rocq c -w -notation-overridden -w -notation-incompatible-prefix test_17_cpp.v
  cpp2v -v -check-types -o test_23_cpp.v test.cpp -- -std=c++23 -w 2>&1 | sed 's/^ *[0-9]* | //'
  rocq c -w -notation-overridden -w -notation-incompatible-prefix test_23_cpp.v

No such temporary is unsupported:

  $ grep -c 'Eunsupported "MaterializeTemporaryExpr"' test_*.v
  test_17_cpp.v:0
  test_20_cpp.v:0
  test_20_cpp_templates.v:0
  test_23_cpp.v:0
  [1]

The owners of the temporaries. The owner is Member where Clang does not record
the variable that the default member initializer is used for (member_owner,
shared, and the initializers in the classes and constructors). In C++23, one
more temporary of a for-range-initializer is kept alive
(https://eel.is/c++draft/class.temporary#7):

  $ for v in 17 20 23; do echo "C++$v"; tr -s ' \n' ' ' < test_${v}_cpp.v | grep -o 'temp_owner[.][A-Za-z]*' | sort | uniq -c | sed 's/^ *//'; done
  C++17
  59 temp_owner.Automatic
  12 temp_owner.Member
  15 temp_owner.Static
  3 temp_owner.Thread
  C++20
  59 temp_owner.Automatic
  12 temp_owner.Member
  15 temp_owner.Static
  3 temp_owner.Thread
  C++23
  60 temp_owner.Automatic
  12 temp_owner.Member
  15 temp_owner.Static
  3 temp_owner.Thread

A structured binding of a tuple-like type whose get function gives a prvalue. In
Clang 21 and 22, the variable of the binding is a reference, which keeps a
temporary alive. Since Clang 23, the variable has the type of the element, and
there is no temporary (https://cplusplus.github.io/CWG/issues/3135.html). Each
version prints the four bindings in one of these two forms:

  $ check_cpp2v_versions tuple.cpp 17 20 23
  cpp2v -v -check-types -o tuple_17_cpp.v tuple.cpp -- -std=c++17 -w 2>&1 | sed 's/^ *[0-9]* | //'
  rocq c -w -notation-overridden -w -notation-incompatible-prefix tuple_17_cpp.v
  cpp2v -v -check-types -o tuple_20_cpp.v tuple.cpp -- -std=c++20 -w 2>&1 | sed 's/^ *[0-9]* | //'
  rocq c -w -notation-overridden -w -notation-incompatible-prefix tuple_20_cpp.v
  cpp2v -v -check-types -o tuple_23_cpp.v tuple.cpp -- -std=c++23 -w 2>&1 | sed 's/^ *[0-9]* | //'
  rocq c -w -notation-overridden -w -notation-incompatible-prefix tuple_23_cpp.v
  $ for v in 17 20 23; do tr -s ' \n' ' ' < tuple_${v}_cpp.v | grep -o -E '\(Bvar "[a-d]" (\(Trv_ref (Tint|\(Qconst Tint\))\) \(Eandclean \(Eextended_temp|(Tint|\(Qconst Tint\)) \(Emember_call)' | wc -l | tr -d ' '; done
  4
  4
  4
