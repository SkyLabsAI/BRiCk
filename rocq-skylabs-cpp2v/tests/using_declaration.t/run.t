What a using-declaration of the main file names must survive pruning, and so
must the types that are only reached through such a name.

  $ cpp2v_command --check-types -o test_cpp.v test.cpp -- -std=c++20
  $ rocq c $CHECK_CPP2V_ROCQC_ARGS -Q . test test_cpp.v
  $ rocq c $CHECK_CPP2V_ROCQC_ARGS -Q . test check.v
