The bases of a class template instance, and what the initializer of a variable
refers to, must survive pruning. The main file names neither of them.

  $ cpp2v_command --check-types -o test_cpp.v test.cpp -- -std=c++20
  $ rocq c $CHECK_CPP2V_ROCQC_ARGS -Q . test test_cpp.v
  $ rocq c $CHECK_CPP2V_ROCQC_ARGS -Q . test check.v
