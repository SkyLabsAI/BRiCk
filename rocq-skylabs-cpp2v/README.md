Code generator for the BRiCk program logic for C++
==================================================

## Dependencies

The dependencies for the code generator are the following:
- A C++ compiler
- The `cmake` tool
- LLVM 20 to 23 (other versions aren't tested in CI)

### Native dependencies: Linux (Ubuntu)

Install the dependencies:
```sh
sudo apt install cmake build-essential
```

Install LLVM 23 following [these directions](https://apt.llvm.org/):
```sh
wget https://apt.llvm.org/llvm.sh
chmod +x llvm.sh
sudo ./llvm.sh 23 all
export PATH=/usr/lib/llvm-23/bin:${PATH}
```

### Native dependencies: OSX

For OSX we recommend clang 23:
```sh
brew install llvm cmake opam
export PATH=$(brew --prefix llvm)/bin:${PATH}
```

## Building

### With the `Makefile`

For building, you should be able to simply run:
```
make -j8
```
which will produce executable `build/cpp2v`.

### With `dune`

Simply run `dune build @cpp2v`.

This assumes that [dune](https://github.com/ocaml/dune) is available.

## Running

### After building with the `Makefile`

Given a C++ source file `CPP_SOURCE`, and a set of compiler flags `FLAGS`, the
following command produces file `AST_FILE`.
```sh
./build/cpp2v -v -o ${AST_FILE} ${CPP_SOURCE} -- ${FLAGS}
```
For a `CPP_SOURCE` named `file.cpp`, a convention that is often followed is
to define `AST_FILE` as `file_cpp.v`.

### After building with `dune`

You can use the following to invoke the `cpp2v` program with the given list of
arguments `ARGS`.
```
dune exec -- cpp2v ${ARGS}
```

## Source locations

The option `--loc-info` selects the kinds of nodes that get a source
location. Its value is a list of kinds, with a comma between the kinds:

- `stmt`: statements.
- `expr`: expressions.
- `decl`: local declarations and bindings.
- `name`: names, atomic names and template arguments.

The default is `--loc-info=stmt,expr,decl`. These two values are not kinds:

- `--loc-info=all` selects all kinds.
- `--loc-info=none` gives no locations. The output has the initial format,
  without annotations. Do not use `none` together with a different value.

An inline `cpp.prog` quotation gets no locations, because its positions are
positions in a temporary file. To get them, give the value of the option in
the attribute `loc_info`, for example `#[loc_info="stmt,expr"]`.

The option does not select files. A node from a header gets a location in
the same way as a node from the main file. Pruning removes the declarations
from headers that the main file does not use.

An output with locations has the located format. To compile it, use the
versions of BRiCk and of the cpp-prog plugin that agree with this `cpp2v`.
This also applies to a file that the option `--templates` makes.

The definitions `source`, `static__source`, `meta__source` and `templates`
continue to give the ordinary values. For an output with the name `source`,
these definitions are also available:

- `located__source` contains the same symbol maps and type maps, for ordinary
  declarations and for templates. Each entry has the type `Ls -> value`.
  Keys, aliases, instances and assertions have no annotations. Apply an entry
  to `no_locations` to get its closed value.
- `loc_table__source` is a primitive array of rows. The `uint63` in an
  annotation is the index of its row. A row contains the file position and
  the spelling position. Byte offsets start at zero. Line numbers and column
  numbers start at one. A position that is not available is
  `dummy_location`.
- `file_names__source` is a primitive array of file names. The `file` field
  of a position is the index of its file name. A path below the working
  directory of `cpp2v` is relative to that directory. Other paths are the
  same as in Clang.

A Rocq primitive array holds a maximum of 4,194,303 elements. `cpp2v` stops
with an error if one of the two tables needs more entries.

The same prefixes apply to a `cpp.prog` quotation that has a name. For a
separate template output, they apply to `templates`. An index is applicable
only in its own output.

The shared definitions of names and types stay closed. A reference to a name
gets the position of the reference. The annotation is around the reference,
thus the shared definition does not change.

All parts of a name get the position of the name. Thus `cpp2v` does not print
an annotation on a name, an atomic name or a template argument if the
annotation around it has the same row. The annotation around it gives the
position.

For Ltac2, use this command:

```coq
Require Import skylabs.lang.cpp.syntax.locations_ltac2.
```

Then do these steps:

1. Apply `SourceLocation.for_source` to the generated constant. The result
   contains the located unit and the two tables.
2. Look up an entry and keep its `Ls` argument abstract.
3. Apply `SourceLocation.split` to a node. The result contains the index and
   the inner term of the node.
4. Apply `SourceLocation.resolve` to the two tables and the index.

Examine the body of a template syntactically. A dependent smart constructor
matches on its operand. If you normalize it on an abstract operand, the
result can contain the full match. Refer to `tests/locations.t/check.v` for
an example.

### Cost of the located format

A located output stores only one unit, `located__source`. The output derives
the ordinary unit from it:

```coq
Definition source :=
  Located.close_with located__source file_names__source loc_table__source.
```

`Located.close_with` is `Located.close` with two more arguments, the tables.
It does not use them. They are there because a tactic reads them from the
definition of `source`. `Located.close` applies each entry of the symbol map and of the type map to
`no_locations`. The generated file does not reduce this definition. Thus each
user of `source` does this work:

- `vm_compute` evaluates a constant when a computation gets it for the first
  time. It keeps the value until the Rocq process stops. Thus the first
  `vm_compute` on `source` runs `Located.close` on the full unit. Subsequent
  computations use the stored value.
- `lazy` and kernel conversion do not use the stored value. They unfold
  `Located.close` only for the entry that the lookup uses. One lookup is
  fast, but each use does the work again.
- `cbv` evaluates the full unit before the lookup, and it does not keep the
  result. Do not use `cbv` on a term that contains `source`.

To see this, use `Set Debug "vmbytecode"`. A computation on `source` shows
`getglobal source`. The body of `source` shows an application of
`Located.close` to `located__source`.

The tables below show measurements from December 2026. The unit is the
`<gtest/gtest.h>` unit of `brick-libgtest`. It has 35,675 symbols and its
options include `--no-pruning`. Each value is from one run. The measurements
are from a version of `cpp2v` that did not have the rule for the parts of a
name. Thus the number of annotations for all kinds is smaller now. The rows
of the tables are these outputs:

- "Plain": the output of `--loc-info=none`.
- "Located, empty": an output in the located format that has no annotations.
  It shows the cost of the format.
- "Located, all kinds": the output of `--loc-info=all`.

The first table shows a file that only loads the unit and counts its symbols
two times with `vm_compute`:

| Output             | Annotations | First computation | Second computation | Peak memory |
|--------------------|------------:|------------------:|-------------------:|------------:|
| Plain              |           0 |            0.15 s |             0.09 s |      877 MB |
| Located, empty     |           0 |            0.66 s |             0.11 s |      931 MB |
| Located, all kinds |     394,727 |            0.83 s |             0.10 s |    1,112 MB |

- The first computation on a located unit of this size is approximately 0.5 s
  to 0.7 s slower.
- The process keeps the located unit and the ordinary unit in memory at the
  same time.

The second table shows one lookup that gives the body of a function, for
different reduction strategies:

| Output             | `vm_compute` | `lazy`  | `cbn` | `cbv`  |
|--------------------|-------------:|--------:|------:|-------:|
| Plain              |      0.003 s | 0.001 s | 2.6 s |  3.3 s |
| Located, empty     |      0.001 s | 0.02 s  | 1.1 s | 17.9 s |
| Located, all kinds |      0.001 s | 0.001 s | 1.1 s | 18.5 s |

- The `vm_compute` values do not include the first computation on `source`.
- `cbn` is slow for each format. The located format does not make it slower.

The third table shows the compilation of the generated file:

| Output             | Time  | Peak memory | Instructions | Size of the `.vo` file |
|--------------------|------:|------------:|-------------:|-----------------------:|
| Plain              | 104 s |     6.09 GB |      1,228 G |                19.0 MB |
| Located, empty     | 105 s |     6.53 GB |      1,246 G |                22.6 MB |
| Located, all kinds | 143 s |     7.42 GB |      1,617 G |                42.5 MB |

## Shared host/Docker execution

The package also installs `cpp2v-run` and `cpp2v-toolchain` for running commands
and generating command adapters against a common host/container environment.
They support explicit TU translation, compilation, and executable tests. Inline
`cpp.prog` translation remains host-only. Docker is opt-in; image choices and
forwarded environment variables remain consumer configuration. See [scripts/README.md](scripts/README.md).

## Directory layout

Directories `src` and `include` hold the implementation of the `cpp2v`. The
directory `llvm-include` additionally contain extensions of LLVM source code
(see [llvm-include/LICENSE.txt](llvm-include/LICENSE.txt) for the license that
is associated to these files).
