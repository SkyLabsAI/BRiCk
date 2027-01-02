cpp2v prints the unsupported template parameter object with its symbol.
The key identifies f<P{3}>, so the type checker sees its body.
  $ check_cpp2v_versions test.cpp 20
  cpp2v -v -check-types -o test_20_cpp.v test.cpp -- -std=c++20 2>&1 | sed 's/^ *[0-9]* | //'
  rocq c -w -notation-overridden -w -notation-incompatible-prefix test_20_cpp.v
  $ grep -m1 -o 'Eunsupported "_Z[A-Za-z0-9_]*"' test_20_cpp.v
  Eunsupported "_ZTAXtl1PLi3EEE"

The member access uses the template parameter object as a const lvalue.
  $ grep -o 'Emember false (Eunsupported "[^"]*" (Tref (Qconst' test_20_cpp.v
  Emember false (Eunsupported "_ZTAXtl1PLi3EEE" (Tref (Qconst
