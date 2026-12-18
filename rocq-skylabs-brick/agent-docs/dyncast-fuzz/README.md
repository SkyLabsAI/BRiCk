# Differential test of `dynamic_cast`

This harness compares `dyncast_loc` (`theories/lang/cpp/logic/dynamic_cast.v`)
with the `dynamic_cast` of clang, gcc and libc++ (Itanium ABI). It makes random
class hierarchies with virtual and non-virtual bases of all access kinds, runs
every `dynamic_cast` between their subobjects, and checks that `dyncast_loc`
gives the result of the compilers, or is stuck (`None`).

The output depends only on the seed and on the number of classes, so a
finding is reproduced from its seed.

## Files

- `gen.py SEED N DIR`: writes `DIR/hSEED.cpp` and `DIR/hSEED.json` for a random
  hierarchy of `N` classes. The program prints the offset of each subobject and
  the result of each cast. All random choices come from `random.Random(SEED)`.
- `run.sh SEED N`: runs `gen.py`, builds the program with clang (libstdc++), gcc
  and clang with libc++ (`-std=c++20 -O1`), runs the three programs, and runs
  `mkcheck.py`. It writes its files next to itself.
- `mkcheck.py SEED`: maps the results to subobjects and writes `hSEED.v.part`: the
  hierarchy as C++ for cpp2v, and the list of checks. A check is the result that
  clang and gcc (both with libstdc++) agree on. The file starts with a comment for
  each cast where the toolchains differ.
- `assemble.sh SEED...`: writes a Rocq file with the checks of each `SEED`. For each
  seed, `Eval vm_compute` prints `(n, (s, wrong))`: `n` checks, `s` of them stuck,
  and the list `wrong` of the checks where `dyncast_loc` gives another result.
  `wrong` must be empty.

## Use

Run the scripts in the build container (clang 22, gcc, libc++), from a copy in a
scratch folder of the worktree, after a build of `@fmdeps/BRiCk/install`:

```sh
cp rocq-skylabs-brick/agent-docs/dyncast-fuzz/*.py rocq-skylabs-brick/agent-docs/dyncast-fuzz/*.sh "$SCRATCH"/
cd "$SCRATCH"
for s in $(seq 1 60); do ./run.sh $s 7; done
./assemble.sh $(seq 1 60) > zz_dyncast_fuzz.v
```

Then put `zz_dyncast_fuzz.v` in `rocq-skylabs-brick/tests/`, build
`rocq-skylabs-brick/tests/zz_dyncast_fuzz.vo` with dune, read the results, and
remove the file. Do not commit it.

## Runs and findings

On 2026-12-01 the harness ran seeds 1 to 60 with `N = 7`, 61 to 110 with `N = 9`
and 111 to 170 with `N = 8`, and found three cases where the toolchains do not do
what the standard requires. BRiCk makes these casts stuck:

- Seeds 106 and 135: clang gives a wrong `src2dst` hint to `__dynamic_cast` when
  a virtual base is reached by a public and a non-public path
  (SkyLabsAI/BRiCk#602). See `cast_ok` in `dynamic_cast.v`.
- Seed 152: the libstdc++ runtime returns null for a cross-cast to such a virtual
  base (SkyLabsAI/BRiCk#603). See `vbase_public` in `dynamic_cast.v`.
