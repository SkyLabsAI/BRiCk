# BRiCk

A program logic for verifying concurrent C++ in Rocq.

## Interfaces

BRiCk has two layers.

- The **heap logic** is the vocabulary for representation predicates (`Rep`s)
  and function specifications: the points-to connective, the primitive `Rep`s,
  the predicates on pointers and values, and the specification notations
  (see [specs.md](theories/noimport/doc/cpp/specs.md)).
- The **program logic** is the set of weakest-precondition (`wp`) rules. These
  rules give the semantics of C++ expressions, statements and functions.

Proof clients use BRiCk together with the automation in
[SkyLabsAI/auto](https://github.com/SkyLabsAI/auto). The client API of
BRiCk + auto is thus:

- the heap logic, which clients use to write predicates and specifications;
- the `go` tactic, which applies the program logic.

Clients do not apply `wp` rules directly, and they never see the `wp` hints of
the automation. Clients see the program logic only through the goals that `go`
leaves when a proof is stuck. Thus, a change to a `wp` rule changes the client
API only if it changes those goals or the proof effort. The constructors and
the arity of the `wp` rules and of the generated C++ ASTs are implementation
details.

### Modular verification

Verification is modular: each function has one canonical specification and one
proof of that specification. A client proof uses the canonical specification
at each call to the function.

Derived or specialized specifications are possible, but use them with caution.
The automation uses only one specification for each function, and it is
awkward to select a different specification at each call site.

## Correctness

The words MUST, SHOULD and CAN show the strength of each requirement.

- **Adequacy.** Proofs must be adequate: a property that a proof shows must
  hold when the compiled program runs. The logic MUST NOT contradict the
  behavior of compilers. The
  [unsoundness gate](https://github.com/SkyLabsAI/auto/blob/main/rocq-skylabs-auto-cpp/tests/unsound/gate-rocq.md)
  defines such a contradiction. A compiler bug is a possible exception.
- **Language extensions.** The logic CAN support language extensions.
- **Future compilers.** Proofs must stay adequate with future compilers. As a
  means to this end, the logic SHOULD NOT accept behavior that the C++
  standard does not define. Each exception needs a review by a human.

  A rule that accepts undefined behavior does not pass the gate if no
  compiler shows the problem. Such an issue stays a
  [conditional finding](https://github.com/SkyLabsAI/auto/blob/main/rocq-skylabs-auto-cpp/tests/unsound/README.md#conditional-results)
  for now, because the review criteria are not yet clear.

## Build & Dependencies

### Building

Building is done via [dune](https://github.com/ocaml/dune) and can be done
using

```sh
$ dune build
```

### Building docs

Run `make -C .. doc`.

## Examples

See the examples in the `tests` directory to get an idea of coverage that the
logic supports. More examples will be added as the feature set evolves.

You can run the tests with:
```sh
$ dune runtest
```

## Repository Layout

- `theories` -- the core Rocq development.
  - `lang/cpp` -- the C++ syntax and semantics
    - `syntax` -- the definition of the C++ AST (abstract syntax tree)
    - `semantics` -- core semantic definitions that are independent of separation logic
    - `logic` -- the separation logic weakest pre-condition semantics
    - `parser` -- the environment used to interpret the generated code.

The prelude extending [stdpp](https://gitlab.mpi-sws.org/iris/stdpp) lives in
the separate package `rocq-skylabs-prelude` (`../rocq-skylabs-prelude`).

## Rocq IDEs

`dune build` generates a `_RocqProject` file next to each theory's `dune` file
(e.g. `theories/lang/cpp/_RocqProject`) for use by Rocq IDEs.
