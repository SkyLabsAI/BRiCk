  $ check_cpp2v test.cpp
  cpp2v -v -check-types -o test_17_cpp.v test.cpp -- -std=c++17 2>&1 | sed 's/^ *[0-9]* | //'
  rocq c -w -notation-overridden -w -notation-incompatible-prefix test_17_cpp.v

Only the attributes of functions are in the output.
  $ grep -o 'attr.Other "[A-Za-z]*"' test_17_cpp.v
  attr.Other "NonNull"
  attr.Other "ReturnsNonNull"
