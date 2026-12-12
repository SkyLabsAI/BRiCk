Compare the default output with a control output that has no annotations. The
fixture has dependent calls, dependent initializers, structured bindings, macros
and flattened labels.

  $ setup_project
  $ cpp2v --no-sharing -o nodes.v fixture.cpp -- -std=c++20
  $ cpp2v --no-sharing --loc-info=none -o plain.v fixture.cpp -- -std=c++20
  $ for k in E S D B N AN A; do grep -q "${k}LocInfo L " nodes.v || echo "missing $k"; done
  $ if grep -q 'LocInfo\|located__\|loc_table__' plain.v; then exit 1; fi
  $ dune build

These outputs must also compile: an output with shared definitions, an output
with only templates and an output with only static declarations.

  $ cpp2v --no-templates --templates meta.v -o ordinary.v fixture.cpp -- -std=c++20
  $ cpp2v --loc-info=all -o headers.v fixture.cpp -- -std=c++20
  $ dune build

A reference to a name has the position of the reference, not the position of
the declaration. The two calls of header_only_location are on different lines
of the main file.

  $ row_line() { grep 'Build_locations' nodes.v | sed -n "$(($1 + 1))p" | sed -E 's/^ *\(Build_locations \(Build_location [0-9]+%uint63 [0-9]+%uint63 ([0-9]+)%uint63.*/line \1/'; }
  $ for i in $(grep -o 'ANLocInfo L [0-9]*%uint63 (Nfunction function_qualifiers.N "header_only_location"' nodes.v | grep -o '[0-9]*%' | tr -d '%'); do row_line $i; done
  line 40
  line 41

cpp2v stops if a table has more entries than a Rocq primitive array can hold.
The hidden option decreases the maximum for this test.

  $ cpp2v --loc-info-max-entries=1 -o limit.v fixture.cpp -- -std=c++20
  the source location row table is full (maximum: 1 entries). Use --loc-info=local or --loc-info=none.
  [1]
