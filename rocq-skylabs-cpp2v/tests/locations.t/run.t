Compare an output that has all kinds of annotations with a control output that
has no annotations. The fixture has dependent calls, dependent initializers, structured bindings, macros
and flattened labels.

  $ setup_project
  $ cpp2v --no-sharing --loc-info=all -o nodes.v fixture.cpp -- -std=c++20
  $ cpp2v --no-sharing --loc-info=none -o plain.v fixture.cpp -- -std=c++20
  $ for k in E S D B N A; do grep -q "${k}LocInfo L " nodes.v || echo "missing $k"; done
  $ if grep -q 'LocInfo\|located__\|loc_table__' plain.v; then exit 1; fi
  $ dune build

These outputs must also compile: an output with shared definitions, an output
with only templates and an output with only static declarations.

  $ cpp2v --no-templates --templates meta.v -o ordinary.v fixture.cpp -- -std=c++20
  $ cpp2v --loc-info=all -o headers.v fixture.cpp -- -std=c++20
  $ dune build

The option --loc-info selects the kinds of nodes that get an annotation. The
default is statements, expressions and declarations.

  $ kinds() { for k in E S D B N A; do grep -q "${k}LocInfo L " $1 && printf '%s ' $k; done; echo; }
  $ cpp2v --no-sharing -o default.v fixture.cpp -- -std=c++20
  $ kinds default.v
  E S D B 
  $ cpp2v --no-sharing --loc-info=stmt,name -o some.v fixture.cpp -- -std=c++20
  $ kinds some.v
  S N A 
  $ cpp2v --loc-info=none,stmt -o bad.v fixture.cpp -- -std=c++20
  --loc-info: do not use 'none' together with a different value
  [1]

A reference to a name has the position of the reference, not the position of
the declaration. The two calls of header_only_location are on different lines
of the main file. cpp2v does not print an annotation on a name or on a part of
a name if the annotation around it has the same row. Thus the annotation of
each call is directly around the name, and an atomic name has no annotation.

  $ row_line() { grep 'Build_locations' nodes.v | sed -n "$(($1 + 1))p" | sed -E 's/^ *\(Build_locations \(Build_location [0-9]+ [0-9]+ ([0-9]+) .*/line \1/'; }
  $ for i in $(grep -o 'ELocInfo L [0-9]* (Eglobal (Nglobal (Nfunction function_qualifiers.N "header_only_location"' nodes.v | grep -o 'L [0-9]*' | tr -d 'L '); do row_line $i; done
  line 40
  line 41
  $ grep -c 'ANLocInfo L ' nodes.v
  0
  [1]

cpp2v stops if a table has more entries than a Rocq primitive array can hold.
The hidden option decreases the maximum for this test.

  $ cpp2v --loc-info-max-entries=1 -o limit.v fixture.cpp -- -std=c++20
  the source location row table is full (maximum: 1 entries). Select fewer kinds of nodes with --loc-info, or use --loc-info=none.
  [1]
