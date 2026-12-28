`if !consteval` is `if consteval` with the two statements exchanged.
Compile the generated Rocq checks and run the program with the same functions.

  $ setup_project
  $ cpp2v -check-types -o test_cpp.v test.cpp -- -std=c++23
  $ dune build
  $ clang++ -std=c++23 -DNATIVE_ORACLE test.cpp -o native
  $ ./native
