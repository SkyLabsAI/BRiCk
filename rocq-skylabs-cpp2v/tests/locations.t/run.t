Compare the default output with an unannotated control, including dependent
calls and initializers, structured bindings, macros and flattened labels.

  $ setup_project
  $ cpp2v --no-sharing -o nodes.v fixture.cpp -- -std=c++20
  $ cpp2v --no-sharing --loc-info=none -o plain.v fixture.cpp -- -std=c++20
  $ for k in E S D B N AN A; do grep -q "${k}LocInfo L " nodes.v || echo "missing $k"; done
  $ if grep -q 'LocInfo\|located__\|loc_table__' plain.v; then exit 1; fi
  $ dune build

Shared definitions, template-only and static-only outputs must also compile.

  $ cpp2v --no-templates --templates meta.v -o ordinary.v fixture.cpp -- -std=c++20
  $ cpp2v --loc-info=all -o headers.v fixture.cpp -- -std=c++20
  $ dune build
