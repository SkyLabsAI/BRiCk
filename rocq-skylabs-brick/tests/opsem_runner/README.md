# `opsem_runner`

Claude (an AI model of Anthropic) wrote this file.

`opsem_runner` runs functions of a C++ translation unit with the complete
machine of `theories/lang/cpp/model/opsem` (`complete = true`). Its purpose is
to compare the machine with a C++ compiler. The runner is the Rocq function
`run_unit` (`theories/lang/cpp/model/opsem/exec/run.v`), extracted to OCaml.

See [below](#limits) for the limitations.

## Files

| File | Content |
|---|---|
| `extract.v` | The extraction to OCaml, and the OCaml code for the parameters that Rocq declares without a definition. |
| `hooks.ml` | References for that OCaml code. |
| `opsem_runner.ml` | The command. |
| `dump_tu.ml` | A template: it writes an extracted translation unit in the OCaml Marshal format. |
| `gen_tags.py` | Writes `exec/tags.v`, the names of constructors for the reports. |

## Build

In a workspace, from its root:

```bash
dune build fmdeps/BRiCk/rocq-skylabs-brick/tests/opsem_runner/opsem_runner.exe
```

After a change of the constructors of `Expr`, `Stmt`, `Cast`, `type` or
`VarDecl` (`syntax/core.v`), or of `focus` or `frame`
(`model/opsem/machine.v`), run this in `rocq-skylabs-brick`:

```bash
python3 tests/opsem_runner/gen_tags.py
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
opsem_runner [--fuel N] [--why] UNIT.tu NAME...
```

Each `NAME` is a function of the unit without parameters. The command prints one
line `NAME = RESULT` for each of them:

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
- [ ] One evaluation order: the left alternative of each choice.
- [ ] `Aassume φ c` and `Acheck φ c` go to `c`: the runner assumes a well-typed AST.
- [ ] The AST has no order for the dynamic initialization (`initializer` is empty): the runner uses the order of the names, after the initializers that it takes for constant. It does not find each constant initialization (for example a `constexpr` constructor). **Wrong value:** a dynamic initializer can read such an object before its initialization, also a `constinit` object. Destructors of objects with static storage duration do not run.
- [ ] An initializer of a global object that the machine does not model stops each entry function of the unit (`startup: unsupported`).
- [ ] The runner gives a body to the allocation and deallocation functions of the standard library that a unit declares without one (`operator new`, `operator delete`, and their array, sized, aligned and placement forms; `malloc` and `free` when cpp2v prints them as builtins).
- [ ] **The memory has no subobjects (missed undefined behavior).** A block is one complete object, and a pointer is used through its address only. The bounds of pointer arithmetic are those of the block. For `struct X { int x[2]; int y; } v;` the runner reads and writes `v.y` through `v.x[2]` and through `int *p = v.x; p[2]`, and accepts `v.x + 3`. The result of a program without undefined behavior does not change.
- [ ] More undefined behavior that the runner does not report: an access through an inactive union member of a type that the active member also permits; an lvalue for the position after the last element of an array; an invalid pointer as the argument of `memcpy`, `memmove`, `memset` or `memcmp` with the size 0; a new object in the storage of a `const` variable of class type; pointer arithmetic at a pointee type that is not similar to the element type; a member access before the constructor or after the destructor; a second destructor call whose body touches no cell; unsequenced side effects; floating-point division by zero; a deallocation function with the wrong alignment. On 82 rows of the corpus (see [Comparison with Clang](#comparison-with-clang)) brick-lean reports undefined behavior, the sanitizers do not, and the runner gives a value.
- [ ] **Missed undefined behavior:** each block starts at an address with a very large alignment, so the runner does not report an object in a buffer of bytes whose alignment is too low (`alignas` is not in the AST).
- [ ] **Missed undefined behavior:** two calls at the same depth that both read an argument from the `va_list` of their caller (C17 7.16/3); `va_arg` at `unsigned char *` for a `char *` argument.
- [ ] **Missed undefined behavior:** an access through an old pointer after a new object of another class reuses the storage, if a scalar member of the same type is at the same address; a difference of two pointers that is not a multiple of the element size.
- [ ] An assignment to a union whose active member is `const` is `unsupported`.
- [ ] An allocation of 4 GiB or more is `unsupported`.
- [ ] An access to a bit-field is `unsupported`. An access at another type is `unsupported`, but for `char` and `unsigned char`, which read and write the object representation (integers, characters, floating-point values but NaN, pointers). A copy of each byte of a pointer gives the same pointer. A pointer that is read from other bytes (integers, or bytes of two pointers) is a pointer into the live block of the address that the bytes give. An operator or a conversion on a byte of a pointer is `unsupported`: `val_related` relates no integer to such a raw byte, so the machine has no step (brick-lean also stops there). An access at `char` gives the byte of the address, because `val_related` has raw bytes only for `unsigned char`. The memory does not keep the value of a padding byte: a program can copy it, and another use is `unsupported`. An object can have some indeterminate bytes; its value is then indeterminate. An access at a scalar type to storage from `malloc` that has no object in these bytes finds a new object of that type.
- [ ] The virtual bases of a complete object are at the offsets that the AST has for the class (`vs_vbases`). A virtual call through a conversion to a virtual base does not check the condition of [class.cdtor]/4 (`vbase_invoke`).
- [ ] A `std::type_info` object is added to the memory at its first use. Its name is the name of the Itanium C++ ABI for the fundamental types, pointers and classes with a simple name; for the other types it is a different string for each type.
- [ ] The runner also gives a body to the byte functions of the C library that a unit declares without one.
- [ ] **Wrong value:** `__builtin_is_constant_evaluated()` is always 0. In an initializer that C++ evaluates at compile time, the value is 1.
- [ ] **Missed undefined behavior:** `std::launder` of a null pointer gives the null pointer. A call of a function through a pointer to a `noexcept` function type runs the function also if its own type is not `noexcept`: the types of the AST have no `noexcept` (SkyLabsAI/BRiCk#633).
- [ ] The use of an indeterminate value is undefined behavior, as in C++20 and C++23. The runner does not model the erroneous behavior of C++26.
- [ ] **Unsupported:** the conversion of an indeterminate `unsigned char` to `std::byte`; the result of an entry function that is indeterminate.
- [ ] The functions of `prim.v` assume a well-typed AST. For an operator whose declared types do not agree with its operands, they can give a result that the machine does not have.
- [ ] The pointers of the runner are those of the model `PTRS_IMPL`. The OCaml code gives the definitions that Rocq does not have: `align_of`, and `raw_byte` (the type of the bytes of the runner, `xbyte`). It also replaces the definition of `global_ptr_encode_vaddr` (the address of a global object) with the addresses of the runner. In Rocq, the runner is a function of the conversions between `xbyte` and `raw_byte` (the class `RawBytes`), so there is no new axiom.

## Comparison with Clang

Corpus: the conformance units of brick-lean (`Examples/cpp`, 548 units). 432 units run natively and through cpp2v; they have 3167 entry functions. Oracle: Clang 22.1.8, `-O0 -fno-elide-constructors`, one build with UBSan and one with ASan. The corpus, the scripts and the results are not in this repository.

| Class of a row | Rows |
|---|---:|
| The machine gives the value of Clang | 1998 |
| The machine and a sanitizer report undefined behavior | 234 |
| The machine stops, not undefined behavior (`unsupported`) | 755 |
| The machine reports undefined behavior, the sanitizers do not, and brick-lean also says undefined behavior, or the native run crashes | 136 |
| The machine reports undefined behavior, Clang gives a value (false undefined behavior, or the sanitizers do not see it) | 12 |
| The machine gives a different value | 4 |
| A sanitizer reports undefined behavior and the machine gives a value | 0 |
| Other (no native result to compare, the result depends on addresses, or the runner did not finish) | 28 |

The table is of 2026-12-31, for the version of SkyLabsAI/BRiCk#729, with the pull requests below it in the stack (among them SkyLabsAI/BRiCk#829, SkyLabsAI/BRiCk#797, SkyLabsAI/BRiCk#769 and SkyLabsAI/BRiCk#772).

The 4 different values and the 12 reports of undefined behavior have these causes. 2 values are defects of Clang, and one value is a hole of the machine and the logic (the sibling base):

- A default member initializer in an aggregate initialization uses the `this` of the enclosing function (`wp_init_initlist_struct`). 1 wrong value. SkyLabsAI/BRiCk#731, which is later than this table, adds the node `Edefault_init` with the correct `this`.
- A virtual call on a sibling base during construction: a known hole, the same in brick-lean. 1 wrong value, 1 report.
- The order of destruction after an exception, and the destruction of the result object if the destructor of a temporary throws: Clang does not follow the standard (SkyLabsAI/BRiCk#780, SkyLabsAI/BRiCk#767). 2 different values.
- Value initialization (`T()`) of a class with virtual bases or with a constructor that is not trivial is not in the AST, thus members are indeterminate. False undefined behavior: 7 reports.
- A conversion to an enumeration out of its range: undefined behavior that the sanitizers do not see. 2 reports.
- `typeid(*p)` with a null `p`: C++ throws, the machine has no step. False undefined behavior: 2 reports.
