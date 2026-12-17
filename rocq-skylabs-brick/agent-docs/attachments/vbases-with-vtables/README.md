# Compiler probes for `vbases-with-vtables.md`

These programs are the probes that section "What compilers do" and the witness table of
[`../../vbases-with-vtables.md`](../../vbases-with-vtables.md) cite. Nothing builds or runs them. They
record what clang 22.1.8 and g++ 14.2.0 did in the `fm-default` container on x86-64. A rerun
on 2026-12-17 with clang 22.1.8 and g++ 15.2.0, at `-O0` and `-O2`, gave the results below.

To run a probe, use the compilers in the `fm-default` container, not a host compiler:

```sh
clang++ -O0 witness_7_gate.cpp -o probe && timeout 5 ./probe; echo "exit $?"
g++ -O2 witness_7_gate.cpp -o probe && timeout 5 ./probe; echo "exit $?"
```

A file whose name ends in `_gate` has the shape of the auto `tests/unsound` gate. It prints
`ENTERED_TEST`, then `REACHED_END_OF_TEST` if `test()` returns. If `test()` loops, `timeout` stops
it with exit status 124.

| File | Note text it supports | Observed |
|---|---|---|
| `witnesses_1_to_4.cpp` | "Probe: construction phase", "Probe: virtual thunks"; witnesses 1 to 4 | `L::f` (1) in `L`'s constructor and destructor bodies; `L::f` through `R`; `this` offsets -40 in `H`, -16 in `L` |
| `witness_7_gate.cpp` | witness 7, SkyLabsAI/BRiCk#562 | `test()` returns with clang and g++ at `-O0`, `-O1`, `-O2` |
| `witness_7_print.cpp` | witness 7 | the `L*` to `I*` offset is garbage in `C`'s constructor and 0 after construction, with both compilers |
| `witness_9_gate.cpp` | witness 9, "Early writes" | clang: `test()` returns; g++: `test()` loops |
| `witness_9_conv_gate.cpp` | "Early writes", with a conversion in `G` | clang: `test()` returns; g++: `test()` loops |
| `witness_9_print.cpp` | "Early writes", with a nearly-empty `VB` | clang prints 22 (both calls reach `G::f`); g++ prints 11 (both reach `L::f`) |
| `gstruct_early_vptr_gate.cpp` | candidate A; merged as SkyLabsAI/auto#752, `tests/unsound/ctor_early_vptr` | clang: `test()` returns; g++: `test()` loops |
| `gstruct_early_vptr_conv_gate.cpp` | candidate A, with a conversion | clang: `test()` returns; g++: `test()` loops |
| `gstruct_dtor_revert_gate.cpp` | candidate B; merged as SkyLabsAI/auto#752, `tests/unsound/dtor_revert_identity` | `test()` returns with both compilers |
| `cdtor4_example.cpp` | the [class.cdtor]/4 example, `V` nearly empty | `a->f()` gives 0 (`V::f`) with both compilers: `V` shares `A`'s slot (§6) |
| `cdtor4_example_fat.cpp` | the [class.cdtor]/4 example, `V` with data | `a->f()`, undefined by [class.cdtor]/4, gives 3 with clang and 1 with g++ |
| `empty_body_dtor.cpp` | "Destructors with empty bodies" | `seen=1` (`B1::f`) with both compilers |
| `shared_slot_layout.cpp` | "One vptr slot per dynamic subobject", §6 | dump the layouts with `clang++ -c -Xclang -fdump-record-layouts -Xclang -fdump-vtable-layouts` |
| `covariant_vbase.cpp` | "Covariant returns"; witness 8 | prints `cov: 1` |
