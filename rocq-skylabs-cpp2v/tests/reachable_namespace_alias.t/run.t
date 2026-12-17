A namespace alias that a retained declaration uses must survive pruning: the
dependent call keeps public_api::function in the generated template body.

  $ cpp2v_command --no-elaborate --check-types -o test_cpp.v test.cpp -- -std=c++20
  $ grep -c dead_alias test_cpp.v
  0
  [1]
  $ rocq c $CHECK_CPP2V_ROCQC_ARGS -Q . test test_cpp.v
  $ rocq c $CHECK_CPP2V_ROCQC_ARGS -Q . test check.v
