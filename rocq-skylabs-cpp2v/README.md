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

`--loc-info=local` (the default) records nodes whose file or spelling
location is in the main file. Use `--loc-info=all` to include headers or
`--loc-info=none` to generate the original unannotated format. Use a matching
BRiCk and cpp-prog plugin when compiling located output, including separate
`--templates` files.

The existing `source`, `static__source`, `meta__source` and `templates`
definitions still return the ordinary semantic values. For an output named
`source`, the following definitions are also available:

- `located__source`: the same symbol and type maps with `Ls -> value` entries
  (both ordinary and template). Keys, aliases, instances and assertions are
  unannotated. Apply an entry to `no_locations` for its closed value.
- `loc_table__source`: a primitive array indexed by the `uint63` in each
  annotation. A row contains both the file and spelling positions. Byte
  offsets are zero-based, lines and columns one-based. Missing positions use
  `dummy_location`.
- `file_names__source`: a primitive array indexed by the `file` field of a
  position. Paths beneath the translator's working directory are relative to
  it. Other paths retain Clang's spelling.

The same prefixes apply to named `cpp.prog` quotations and to `templates`
for a separate template output. Indices are local to one output. Shared
name/type definitions remain closed; a reference can carry a location without
changing the shared definition.

For Ltac2, `Require Import skylabs.lang.cpp.syntax.locations_ltac2.` and use
`SourceLocation.for_source` on the generated constant to get the located TU
and both tables. Look up an entry, keep its `Ls` argument abstract, and use
`SourceLocation.split` on a node to obtain its index and inner term.
`SourceLocation.resolve` takes both tables and the index. Inspect template
bodies syntactically: normalizing a dependent smart constructor on an abstract
operand can expand its pattern match. See `tests/locations.t/check.v` for a
working example.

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
