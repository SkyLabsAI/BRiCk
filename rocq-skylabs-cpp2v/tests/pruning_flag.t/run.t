By default, declarations in headers that are unreachable from the main file are
pruned.

  $ cpp2v_command --no-elaborate --check-types -o pruned.v test.cpp -- -std=c++20
  $ for name in LiveHeader live_header root; do grep -q "\"$name\"" pruned.v || echo "missing $name"; done
  $ grep -E '"DeadHeader"|"dead_header"' pruned.v
  [1]
  $ rocq c -w -notation-overridden -w -notation-incompatible-prefix pruned.v

The --no-pruning flag restores the complete translation-unit output.

  $ cpp2v_command --no-pruning --no-elaborate --check-types -o unpruned.v test.cpp -- -std=c++20
  $ for name in LiveHeader live_header DeadHeader dead_header root; do grep -q "\"$name\"" unpruned.v || echo "missing $name"; done
  $ rocq c -w -notation-overridden -w -notation-incompatible-prefix unpruned.v
