Valid compile-time string literal feature query translates cleanly:
  $ cpp2v -check-types -o ok_cpp.v ok.cpp -- -std=c++20 --target=x86_64-linux-gnu
  $ grep -E "__builtin_cpu_supports|has_avx2" ok_cpp.v
  #[local] Definition n1 : name := (Nglobal (Nid "__builtin_cpu_supports")).
  #[local] Definition n2 : name := (Nglobal (Nfunction function_qualifiers.N "has_avx2" nil)).
          (Some (Builtin "__builtin_cpu_supports"))))

Runtime const char* pointer is rejected by Clang at compile time:
  $ set -o pipefail; cpp2v -o nonlit_cpp.v nonliteral.cpp -- -std=c++20 --target=x86_64-linux-gnu 2>&1 | sed "s|[^ ]*/nonliteral.cpp|nonliteral.cpp|"
  nonliteral.cpp:2:10: error: expression is not a string literal
      2 |   return __builtin_cpu_supports(s);
        |          ^                      ~
  1 error generated.
  Error while processing nonliteral.cpp.
  [1]

nullptr is rejected by Clang at compile time:
  $ set -o pipefail; cpp2v -o null_cpp.v nullptr.cpp -- -std=c++20 --target=x86_64-linux-gnu 2>&1 | sed "s|[^ ]*/nullptr.cpp|nullptr.cpp|"
  nullptr.cpp:2:10: error: expression is not a string literal
      2 |   return __builtin_cpu_supports(nullptr);
        |          ^                      ~~~~~~~
  1 error generated.
  Error while processing nullptr.cpp.
  [1]

Unknown feature literal emits a Clang warning (accepted with warning by pinned Clang):
  $ set -o pipefail; cpp2v -o unknown_cpp.v unknown.cpp -- -std=c++20 --target=x86_64-linux-gnu 2>&1 | sed "s|[^ ]*/unknown.cpp|unknown.cpp|"
  unknown.cpp:2:10: warning: invalid cpu feature string for builtin
      2 |   return __builtin_cpu_supports("not_a_real_feature");
        |          ^                      ~~~~~~~~~~~~~~~~~~~~
  1 warning generated.
