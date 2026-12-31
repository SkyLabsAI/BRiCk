  $ check_cpp2v_versions test.cpp 23
  cpp2v -v -check-types -o test_23_cpp.v test.cpp -- -std=c++23 2>&1 | sed 's/^ *[0-9]* | //'
  rocq c -w -notation-overridden -w -notation-incompatible-prefix test_23_cpp.v
  $ grep -c Tunsupported test_23_cpp.v
  0
  [1]

The deduction guide gives the type of the cast.
  $ cpp2v_command --no-sharing -o cast.v test.cpp -- -std=c++23
  $ grep -o 'Efunctional_cast (Cctor (Tnamed (Ninst (Nglobal (Nid "Pun")).*' cast.v
  Efunctional_cast (Cctor (Tnamed (Ninst (Nglobal (Nid "Pun")) ((Atype Tlong) :: nil)))) (Tnamed (Ninst (Nglobal (Nid "Pun")) ((Atype Tlong) :: nil)))
