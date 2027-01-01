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
  and to specifications. Keep these changes small relative to the PR scope,
  and list them in the pull request description.
- Do not make a change to the `wp` rules more invasive than the task needs.
- Assess the client impact of a change through the churn in idiomatic client
  proof scripts and through the changes that it mandates to client
  specifications. Changes to implementation details, such as the constructors
  of the generated C++ ASTs, are not client impact.
- Do not describe changes to the goals that the proof automation leaves in the
  documentation for humans. This includes [CHANGES.md](CHANGES.md). If agents
  need the description for proof repair, put it in SkyLabsAI/auto, as the
  `AGENTS.md` of that repository says.
- Before you label an issue or a pull request, read
  [Label for adequacy defects](rocq-skylabs-brick/README.md#label-for-adequacy-defects).
- If the logic accepts behavior that the C++ standard does not define, but no
  compiler shows a problem, report it as a conditional finding. Report such an
  issue when you notice it, or when it is relevant to a new feature. Do not
  hunt for such issues in existing features yet.
