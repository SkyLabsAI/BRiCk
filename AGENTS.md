# Repository Guide

This repository hosts a collection of Rocq (Coq) packages as well as Rocq-related tools.

## Rocq Style

Follow the conventions in [ROCQ_STYLE.md](ROCQ_STYLE.md).

## OCaml Style

Always use `dune b @fmt` to re-format OCaml code according to the coding convention.

## Using dune

You can **NOT** run two instances of `dune` in parallel. Run them sequentially or pass multiple arguments to `dune` in order to build multiple targets.

## Interfaces and Review

Read the "Interfaces" and "Correctness" sections of
[rocq-skylabs-brick/README.md](rocq-skylabs-brick/README.md) before you change
the logic.

- Human reviewers want to understand and review each change to the heap logic
  and to specifications. Keep these changes small, and list them in the pull
  request description.
- Do not make a change to the `wp` rules more invasive than the task needs.
- C++ ASTs are generated. Their constructors, representation and arity are
  implementation details for typical proof clients, not compatibility
  requirements. Assess the client impact of a change through the goals and
  the proof effort of client proofs.
- Keep one canonical specification and one proof for each function. Add a
  derived or specialized specification only when it is necessary, because
  client proofs use one specification for each function.
- If the logic accepts behavior that the C++ standard does not define, but no
  compiler shows a problem, report it as a conditional finding. Report such an
  issue when you notice it, or when it is relevant to a new feature. Do not
  hunt for such issues in existing features yet.
