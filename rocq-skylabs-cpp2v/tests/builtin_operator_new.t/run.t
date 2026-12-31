The calls of __builtin_operator_new and __builtin_operator_delete type-check in
each usual form.
  $ check_cpp2v calls.cpp
  cpp2v -v -check-types -o calls_17_cpp.v calls.cpp -- -std=c++17 2>&1 | sed 's/^ *[0-9]* | //'
  rocq c -w -notation-overridden -w -notation-incompatible-prefix calls_17_cpp.v
  $ check_cpp2v vector.cpp
  cpp2v -v -check-types -o vector_17_cpp.v vector.cpp -- -std=c++17 2>&1 | sed 's/^ *[0-9]* | //'
  rocq c -w -notation-overridden -w -notation-incompatible-prefix vector_17_cpp.v
