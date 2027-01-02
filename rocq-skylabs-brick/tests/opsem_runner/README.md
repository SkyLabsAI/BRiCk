# `opsem_runner`

Claude (an AI model of Anthropic) wrote this file.

`opsem_runner` runs functions of a C++ translation unit with the complete
machine of `theories/lang/cpp/model/opsem` (`complete = true`). Its purpose is
to compare the machine with a C++ compiler. The runner is the Rocq functions
`startup` and `run_entry` (`theories/lang/cpp/model/opsem/exec/run.v`), extracted
to OCaml.

See [below](#limits) for the limitations.

## Files

| File | Content |
|---|---|
| `extract.v` | The extraction to OCaml, and the OCaml code for the parameters that Rocq declares without a definition. |
| `hooks.ml` | References for that OCaml code. |
| `opsem_runner.ml` | The command. |
| `dump_tu.ml` | A template: it writes an extracted translation unit in the OCaml Marshal format. |
| `member_pointers/` | C++ programs for pointers to members: one function for each form, with its result in a comment. No build uses them. |

## Build

In a workspace, from its root:

```bash
dune build fmdeps/BRiCk/rocq-skylabs-brick/tests/opsem_runner/opsem_runner.exe
```

## Translate a C++ file

1. Translate the file with cpp2v. The entry functions that the runner calls
   have no parameters.

   ```bash
   cpp2v -v --no-templates unit.cpp -o unit_cpp.v -- -std=c++20 -fno-elide-constructors
   ```

2. Add the extraction of the translation unit at the end of `unit_cpp.v`. The
   options must be those of `extract.v`: the runner reads the value with its own
   types.

   ```coq
   Require Extraction.
   From Stdlib Require Import ExtrOcamlBasic ExtrOcamlNatBigInt ExtrOcamlZBigInt
     ExtrOCamlInt63 ExtrOCamlPString.
   Extraction Language OCaml.
   Definition unit_tu : translation_unit := source.
   Extraction "tu.ml" unit_tu.
   ```

3. Compile `tu.ml` with `dump_tu.ml`, and write the output of that program to
   `unit.tu`. In dune, use a `rocq.extraction` stanza as in the `dune` file of
   this directory, and an executable with the libraries `zarith` and
   `rocq-runtime.kernel`.

## Run

```
opsem_runner [--fuel N] [--why] [--seed N] [--runs N] UNIT.tu NAME...
opsem_runner [--fuel N] [--why] --all N UNIT.tu NAME...
opsem_runner [--fuel N] [--why] --path I.I... UNIT.tu NAME...
```

Each `NAME` is a function of the unit without parameters.

The machine is nondeterministic: for example, C++ does not give the order of the
evaluation of the arguments of a call. A run takes one path through the steps of
the machine.

- **`--seed N`** makes the choices with a pseudorandom generator. The same seed gives
  the same path. Without this option, the command selects a seed. The first line
  of the output is always `# seed: N`.
- **`--runs N`** makes `N` runs for each function, with the seeds from the first seed.
- **`--all N`** tries all paths, at most `N` for each function.
- **`--path`** repeats the path that `--all` printed.

For one seed, the command prints one line `NAME = RESULT` for each function. For
the other forms, it prints one line for each different result, with the first seed or path that
gives it and the number of runs. A summary follows:

```
$ opsem_runner --all 100 unit.tu args2
args2 = 12	[path 0; 1]
args2 = 21	[path 1; 1]
# args2: all 2 paths
```

Only the summary `all N paths` says that the machine has no other result, if no
result is `unsupported`: the runner does not know what follows such a stop.
`N paths, not all` means that the limit was too low, or that a run failed or
did not end (`out of fuel`).
`but a value that C++ leaves open can change the result` means that the program
computes such a value, and that the machine permits more of them than the runner
tries: the number of an address, the bits of a NaN, or the result of `memcmp` or
`strcmp`, of which C gives only the sign.

| `RESULT` | Meaning |
|---|---|
| an integer | the value of the call (an integer or character type) |
| `void`, `pointer`, `float`, `value` | the call returned; the command does not print such a value |
| `UB` | undefined behavior. With `--why`, a line `# NAME: TEXT` gives the reason. |
| `unsupported: TEXT` | the machine or the runner does not model something; this is not undefined behavior |
| `out of fuel` | the call needs more than `N` steps (default: 10000000) |
| `startup: RESULT` | a stop in the initialization of the objects with static storage duration |

A stop is `UB` only if the runner has a reason that names the undefined
behavior. Each other stop is `unsupported`.

## Limits

A pull request that removes a limit checks its box.

- [ ] No lemma connects `xstep` to the step relation `mstep`. The functions for `Apure` and `Amem` are a second definition of these steps.
- [ ] `--all` does not try two orders if it can see that they give the same result: an operand is a literal, or both operands only read (`x_order_free` and `x_pick` in `step.v`). No lemma says that this is right.
- [ ] The address of a new object is above or below the addresses of all older objects that the runner placed on the same side. A run with a seed takes both, `--all` takes only the addresses above. The runner never gives the address of a dead object to a new object, but a comparison with a pointer to a dead object has both results. The order of the global objects is fixed.
- [ ] The bits of a NaN are those that the functions of `float_value` compute, or the same with the other sign (only with a seed). The machine permits each NaN.
- [ ] `Aassume φ c` and `Acheck φ c` go to `c`: the runner assumes a well-typed AST.
- [ ] The AST has no order for the dynamic initialization (`initializer` is empty): the runner uses the order of the names, after the initializers that it takes for constant. It does not find each constant initialization (for example a `constexpr` constructor). **Wrong value:** a dynamic initializer can read such an object before its initialization, also a `constinit` object. Destructors of objects with static storage duration do not run.
- [ ] An initializer of a global object that the machine does not model stops each entry function of the unit (`startup: unsupported`).
- [ ] The runner gives a body to the allocation and deallocation functions of the standard library that a unit declares without one (`operator new`, `operator delete`, and their array, sized, aligned and placement forms; `malloc` and `free` when cpp2v prints them as builtins).
- [ ] **The memory has no subobjects (missed undefined behavior).** A block is one complete object, and a pointer is used through its address only. The bounds of pointer arithmetic are those of the block. For `struct X { int x[2]; int y; } v;` the runner reads and writes `v.y` through `v.x[2]` and through `int *p = v.x; p[2]`, and accepts `v.x + 3`. The result of a program without undefined behavior does not change.
- [ ] More undefined behavior that the runner does not report: an access through an inactive union member of a type that the active member also permits; an lvalue for the position after the last element of an array; an invalid pointer as the argument of `memcpy`, `memmove`, `memset` or `memcmp` with the size 0; a new object in the storage of a `const` variable of class type; pointer arithmetic at a pointee type that is not similar to the element type; a member access before the constructor or after the destructor; a second destructor call whose body touches no cell; unsequenced side effects; floating-point division by zero; a deallocation function with the wrong alignment. On 82 rows of the corpus (see [Comparison with Clang and GCC](#comparison-with-clang-and-gcc)) brick-lean reports undefined behavior, the sanitizers do not, and the runner gives a value.
- [ ] **Missed undefined behavior:** each block starts at an address with a very large alignment, so the runner does not report an object in a buffer of bytes whose alignment is too low (`alignas` is not in the AST).
- [ ] **Missed undefined behavior:** two calls at the same depth that both read an argument from the `va_list` of their caller (C17 7.16/3); `va_arg` at `unsigned char *` for a `char *` argument.
- [ ] **Missed undefined behavior:** an access through an old pointer after a new object of another class reuses the storage, if a scalar member of the same type is at the same address; a difference of two pointers that is not a multiple of the element size.
- [ ] An assignment to a union whose active member is `const` is `unsupported`.
- [ ] An allocation of 4 GiB or more is `unsupported`.
- [ ] An access to a bit-field is `unsupported`. An access at another type is `unsupported`, but for `char` and `unsigned char`, which read and write the object representation (integers, characters, floating-point values but NaN, pointers). A copy of each byte of a pointer gives the same pointer. A pointer that is read from other bytes (integers, or bytes of two pointers) is a pointer into the live block of the address that the bytes give. An operator or a conversion on a byte of a pointer is `unsupported`: `val_related` relates no integer to such a raw byte, so the machine has no step (brick-lean also stops there). An access at `char` gives the byte of the address, because `val_related` has raw bytes only for `unsigned char`. The memory does not keep the value of a padding byte: a program can copy it, and another use is `unsupported`. An object can have some indeterminate bytes; its value is then indeterminate. An access at a scalar type to storage from `malloc` that has no object in these bytes finds a new object of that type. The same is true if these bytes are objects of type `unsigned char`, for example after a `memcpy`. **Missed undefined behavior:** this is also so if the program created them as members of a class. An enumeration whose underlying type is `char` or `bool` is `unsupported` there.
- [ ] The virtual bases of a complete object are at the offsets that the AST has for the class (`vs_vbases`). A virtual call through a conversion to a virtual base does not check the condition of [class.cdtor]/4 (`vbase_invoke`).
- [ ] A `std::type_info` object is added to the memory at its first use. Its name is the name of the Itanium C++ ABI for the fundamental types, pointers and classes with a simple name; for the other types it is a different string for each type.
- [ ] The runner also gives a body to the byte functions of the C library that a unit declares without one.
- [ ] **Wrong value:** `__builtin_is_constant_evaluated()` is always 0. In an initializer that C++ evaluates at compile time, the value is 1.
- [ ] **Missed undefined behavior:** `std::launder` of a null pointer gives the null pointer. A call of a function through a pointer to a `noexcept` function type runs the function also if its own type is not `noexcept`: the types of the AST have no `noexcept` (SkyLabsAI/BRiCk#633).
- [ ] The use of an indeterminate value is undefined behavior, as in C++20 and C++23. The runner does not model the erroneous behavior of C++26.
- [ ] **Unsupported:** the conversion of an indeterminate `unsigned char` to `std::byte`; the result of an entry function that is indeterminate.
- [ ] The functions of `prim.v` assume a well-typed AST. For an operator whose declared types do not agree with its operands, they can give a result that the machine does not have.
- [ ] The pointers of the runner are those of the model `PTRS_IMPL`. The OCaml code gives the definitions that Rocq does not have: `align_of`, and `raw_byte` (the type of the bytes of the runner, `xbyte`). It also replaces the definition of `global_ptr_encode_vaddr` (the address of a global object) with the addresses of the runner. In Rocq, the runner is a function of the conversions between `xbyte` and `raw_byte` (the class `RawBytes`), so there is no new axiom.

## Comparison with Clang and GCC

**Each result of a compiler must be one of the results of the machine.** The
machine can have more behaviors than a compiler, but not fewer: with fewer, a
proof can exclude something that a compiler does. So the comparison uses
`--all`, and one path that agrees is not enough.

Corpus: the conformance units of brick-lean (`Examples/cpp`, 548 units). 432 units run natively and through cpp2v; they have 3167 entry functions. The native results are those of Clang 22.1.8 and GCC 15.2 at `-O0` and `-O2` with `-fno-elide-constructors`, and of two builds of Clang with UBSan and ASan. GCC does not compile the units of 286 functions. The corpus, the scripts and the results are not in this repository. The limit was 300 paths for each function; no function needs more.

| Class of a function | Functions |
|---|---:|
| Each compiler result is a result of the machine | 2041 |
| The machine and a sanitizer report undefined behavior | 237 |
| The machine stops, not undefined behavior (`unsupported`) | 678 |
| The machine reports undefined behavior on each path, and the sanitizers do not | 149 |
| The machine reports undefined behavior only on some paths, and the sanitizers do not | 2 |
| **A compiler gives a result that the machine gives on no path** | **12** |
| The compilers give no value, for example because the program crashes, or the two sanitizer builds differ | 44 |
| The runner did not finish in 40 seconds | 4 |

The table is of 2027-01-02, with SkyLabsAI/BRiCk#877. The 12 functions with too few behaviors:

| Function | Machine | Clang | GCC | Cause |
|---|---|---|---|---|
| `agg_default_owner` | 42 | 7 | 7 | A default member initializer in an aggregate initialization uses the `this` of the enclosing function. SkyLabsAI/BRiCk#731 corrects it. |
| `exncls_array_args_prefix` | 59 | 59 | 50 | The order of the array bound and the placement arguments of a new-expression: SkyLabsAI/BRiCk#885. |
| `nrvo_initializer_cleanup`, `immediate_cleanup_throws` | 1, 19 | 0, 9 | 1, 19 | Clang does not destroy a complete object if the destructor of a temporary throws: SkyLabsAI/BRiCk#767. |
| `sibling_hole`, `rtti_sibling_ctor_typeid_mo` | 1 | 7, 0 | 1 | A virtual call or `typeid` on a sibling base during construction: a known hole. |
| `sb_initializer_cleanup` | 3123 | 3123 | 33 | The end of the temporaries in the initializer of a tuple-like structured binding. GCC 15 destroys them after the bindings, GCC 12 to 14 before. |
| `sb_nested_reference_gap` | 7 | 7 | 0 | Clang destroys a temporary too early if it is bound to a reference member: SkyLabsAI/BRiCk#873. |
| `vbase_inherited_omitted` | 721 | 721 | 720 | GCC does not evaluate the argument of an inherited constructor whose virtual base is already initialized. |
| `se_cast_bound_unevaluated` | 1 | 1 | 2 | GCC evaluates the bound of a variable-length array in `sizeof`: SkyLabsAI/BRiCk#793. |
| `ended_scalar_read_mo`, `pd_heap_read_after_mo` | 7, 5 | 7, 5 | 0 at `-O2` | Undefined behavior that the runner does not report: the read of a scalar object after the end of its lifetime. |

Two functions have undefined behavior only on some paths:

- `exncls_args_order`: the evaluation order that C++ permits there, but that neither compiler uses, reads through a null pointer.
- `extended_array_rollback`: the machine can destroy the temporaries of array elements before the elements, as Clang and GCC do in other programs (SkyLabsAI/BRiCk#780, SkyLabsAI/BRiCk#781). Here, the destructor of an element reads such a temporary.

The 149 functions with undefined behavior on each path: brick-lean says undefined behavior too for 136 of them. The others are these:

- A virtual call on a sibling base during destruction: 1.
- Value initialization (`T()`) of a class with virtual bases or with a constructor that is not trivial is not in the AST, thus members are indeterminate. False undefined behavior: 8.
- A conversion to an enumeration out of its range: undefined behavior that the sanitizers do not see. 2.
- `typeid(*p)` with a null `p`: C++ throws, the machine has no step. False undefined behavior: 2.

The reduction of the orders in `--all` was checked on this corpus, before SkyLabsAI/BRiCk#740: without it, each function gives the same set of values. 72 functions are not in this check, because they need more than 1500 paths or 40 seconds then.
