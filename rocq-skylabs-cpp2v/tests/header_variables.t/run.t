Pruning keeps the variables of a header that are in each object file that
includes the header, with their initializers: the dynamic initialization runs
before main, also if nothing refers to the variable.

  $ cpp2v_command --check-types -o test_cpp.v test.cpp -- -std=c++20
  $ grep -c unused_template test_cpp.v
  0
  [1]
  $ rocq c $CHECK_CPP2V_ROCQC_ARGS -Q . test test_cpp.v
  $ rocq c $CHECK_CPP2V_ROCQC_ARGS -Q . test check.v
