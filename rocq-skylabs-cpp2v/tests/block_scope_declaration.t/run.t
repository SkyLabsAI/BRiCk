A function or variable can have its first declaration in the body of a header
function. If pruning drops that function, then a later declaration must be
emitted in its place.

  $ cpp2v_command --check-types -o test_cpp.v test.cpp -- -std=c++20
  $ grep -c unused test_cpp.v
  0
  [1]
  $ rocq c $CHECK_CPP2V_ROCQC_ARGS -Q . test test_cpp.v
  $ rocq c $CHECK_CPP2V_ROCQC_ARGS -Q . test check.v
