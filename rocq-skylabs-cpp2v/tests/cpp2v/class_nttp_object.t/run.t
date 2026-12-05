The template parameter object is unsupported: cpp2v marks references to it
with its symbol. The name of f<P{3}> has an unsupported atom, so cpp.prog
drops that symbol, and the type check accepts references to dropped symbols.
  $ check_cpp2v_versions test.cpp 20
  cpp2v -v -check-types -o test_20_cpp.v test.cpp -- -std=c++20 2>&1 | sed 's/^ *[0-9]* | //'
  rocq c -w -notation-overridden -w -notation-incompatible-prefix test_20_cpp.v
  $ grep -m1 -o 'Eunsupported "_Z[A-Za-z0-9_]*"' test_20_cpp.v
  Eunsupported "_ZTAXtl1PLi3EEE"
