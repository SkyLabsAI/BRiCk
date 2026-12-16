The functions that Clang emits in each object file are kept, with what they use,
also if the main file does not use them.

  $ cpp2v_command --no-elaborate --check-types -o test_cpp.v test.cpp -- -std=c++20
  $ for name in root external external_c external_ns runs_before_main method specialized reached_inline Reached; do grep -q "\"$name\"" test_cpp.v || echo "missing $name"; done

The other functions are pruned.

  $ grep -iE '"dead' test_cpp.v
  [1]
  $ rocq c -w -notation-overridden -w -notation-incompatible-prefix test_cpp.v
