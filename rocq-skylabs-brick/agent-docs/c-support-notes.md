# Support for C that shares the C++ heap logic: initial study

*Written by Claude (Fable 5.2) on behalf of Paolo, 2026-12-06.*

This note records an initial study. It is not a design and it is not maintained
with the code. Paths are relative to `rocq-skylabs-brick/theories/lang/cpp`.

The question: can BRiCk get sound support for C, such that C and C++ functions
can call each other and share memory? The plan under study keeps one heap logic
and one notion of translation unit for the two languages. C gets its own
expression and statement AST and its own weakest-precondition rules.

## 0. Status of the evidence

- The study read `theories/Ast.v`, `README.md` and `PERFORMANCE.md` of
  SkyLabsAI/rocq-clang-c in full, at commit `43f1f0d`. It did not read the
  exporter (`src/AstExporter.cpp`).
- Subagents made a survey of the BRiCk tree and of the literature. Claude
  checked the BRiCk statements of sections 1 and 3 against the code. Claude did
  not check each literature statement against its source.
- For the literature, section 4 says which sources a subagent read and which
  statements are from memory.
- Clause numbers of the C and C++ standards are not quoted here. Get them from
  the current drafts before you use them.
- This study built and proved nothing. The results of section 3.3 on
  implicit object creation are from the prototype in SkyLabsAI/BRiCk#647 and
  SkyLabsAI/auto#854, which has its own status.

## 1. What the heap logic needs from the syntax

The heap logic is `semantics/` and the predicates in `logic/pred.v`,
`logic/heap_pred/`, `logic/raw.v`, `logic/layout.v`, `logic/cptr.v`.

- All heap-logic primitives take `type`, `name`, `genv` or `translation_unit`.
  No primitive takes an `Expr` or a `Stmt`.
- `type` and `name` are in one mutual inductive block with `Expr` and `Stmt`
  (`syntax/core.v`). The links are `Tvariable_array`, `Tdecltype`, `Texprtype`
  and the template argument `Avalue`.
- `translation_unit.symbols` contains function bodies, and `Struct` contains
  field initializers. The heap logic does not examine them:
  - `denoteSymbol` (`logic/translation_unit.v`) only tests if a body is present.
  - `sub_module` compares bodies and initializers by equality.
- `cptrR` (`logic/cptr.v`) is defined with `wp_fptr`, which is a parameter of
  the program logic. Its shape is not specific to C++: the arguments are
  pointers to materialized objects.
- A type is a closed term, and records are identified by name. `Tnamed "foo"`
  has the same meaning in each translation unit, and `sub_module` links units
  through tables keyed by name. A shared format must keep this property.

Thus a second language must share `type`, `name` and the type table of
`translation_unit`, or embed its types into them.

## 2. rocq-clang-c compared with the BRiCk AST

The rocq-clang-c AST cannot be the shared format for types as it is, because of
the first two style differences below. Its expression and statement part could
be the C front end.

### 2.1 Differences caused by the language

| Area | In rocq-clang-c, not in BRiCk | In BRiCk, not necessary for C |
|---|---|---|
| Types | `_Atomic`, `_Complex`, `restrict`, `_BitInt`, vectors, block pointers, `typeof`, functions without prototype, the `static` and `*` array modifiers | references, member pointers, `Tdecltype`, template parameters, `Tresult_*` |
| Names | identifiers and one mangled name | scoped names, `Nfunction` with parameter types, `Ninst`, constructor, destructor and operator names |
| Declarations | tentative definitions, `register`, `auto`, records that are only lists of fields | bases, virtual functions, overrides, constructors, destructors, methods, namespaces, template tables |
| Expressions | designated initializers, compound literals, `_Generic`, statement expressions, `va_arg`, `#embed`, fixed point, `__builtin_choose_expr`, address of a label | `Econstructor`, `new`, `delete`, `this`, lambdas, exceptions, the C++ cast forms, temporaries and their cleanup |
| Statements | indirect `goto`, GCC assembly | range `for`, `try` |

One difference of semantics is visible in the AST. A copy of a C struct is an
lvalue-to-rvalue cast of a struct lvalue. In C++ it is a call of a constructor.

### 2.2 Differences of style

These do not depend on the language.

1. **Graph or tree.** In rocq-clang-c, each reference is a `node_id` into an
   array that belongs to one translation unit. BRiCk nests terms. A `node_id`
   has no meaning out of its unit, a lookup can fail, and structural recursion
   is not available.
2. **Identity.** rocq-clang-c refers to records and declarations by node, and
   keeps the redeclaration chains and the lexical and semantic contexts of
   Clang. BRiCk merges each entity into one table entry keyed by name.
3. **Sugar.** rocq-clang-c keeps typedef, elaborated, decayed, attributed and
   parenthesis nodes, `TypeLoc` nodes, and an optional canonical type. BRiCk
   emits types without most sugar.
4. **Node wrapper.** Each expression record contains its type, value category
   and object kind. BRiCk encodes the value category in the constructor and
   computes types.
5. **Source data.** rocq-clang-c keeps locations, macro expansion chains and
   attribute spellings. BRiCk keeps almost none.
6. **Strings.** Integer literal values, calling conventions, some cast kinds
   and trait names are interned strings. BRiCk uses `Z` and typed enumerations.
7. **Layout.** Each rocq-clang-c type node has the size and alignment from
   Clang, and each record has a full layout in bits. BRiCk computes `size_of`
   in Rocq from the ABI and stores only the layout of records.
8. **Qualifiers.** rocq-clang-c has a qualifier record on each type node.
   BRiCk has the `Tqualified` constructor.
9. **Libraries.** rocq-clang-c uses the Rocq standard library `string` and
   `PrimInt63`. BRiCk uses stdpp and `PrimString`.
10. **Cost.** `PERFORMANCE.md` reports approximately 0.8 KiB of `.v` text for
    each node, 17 s to 142 s and 1 GiB to 2 GiB for a usual unit, and 487 MiB,
    11 minutes and 13.6 GiB for the SQLite amalgamation. No cpp2v measurement
    on the same inputs is available.

### 2.3 Possible structure

1. Emit C types as BRiCk `type` terms and C records as `Gstruct` or `Gunion`
   without bases. C needs some additions (`_Atomic`, `restrict`, functions
   without prototype). Variable-length arrays stay unsupported at first,
   because `Tvariable_array` contains a C++ `Expr`.
2. Give the heap logic a C unit in which each function has no body, and keep
   the C bodies in a separate map. `denoteSymbol` then gives only `svalidR`
   for such a function. The C side must supply the equivalent of `code_at`.
   This is an open design point.
3. For the front end, the options are a pass from rocq-clang-c type and
   declaration nodes to BRiCk terms, or a C mode in cpp2v. cpp2v stops on C
   input at this time ("cpp2v requires a C++ language mode").

To move `type` out of the mutual block with `Expr` is possible, but it changes
all of `syntax/core.v` and its clients.

Not examined: if C names agree with the names that cpp2v prints for
`extern "C"` declarations, and if the two front ends give the same names to
anonymous records.

## 3. Differences between C and C++ at the level of the heap

No difference found needs a new predicate. C needs rules that BRiCk does not
have at this time.

### 3.1 Records of size zero

- GNU C permits a struct without members and gives it size 0. ISO C does not
  permit it. In C++, each complete object has a size of 1 or more. A header
  shared by the two languages then gives two layouts. This is an ABI defect of
  the program, not of the logic.
- The size of a record is in the type table (`s_size`), and `sub_module` wants
  equal records. If the C front end records size 0, a C unit and a C++ unit
  that define the struct do not link in the logic. That is correct.
- `type_ptr_strict_valid` is not correct for an object of size 0 at the end of
  its parent. BRiCk has a special case for arrays of size 0
  (`zero_sized_array`). Records of size 0 and flexible array members would
  need the same.
- Proposal: the C front end emits `Gunsupported` for such records at first.

### 3.2 Access to a union member that is not active

- C permits a store to `u.x` and then a read of `u.y`, through the union
  lvalue only. The read interprets the bytes again. C++ makes the read
  undefined, with an exception for a common initial sequence.
- GCC documents this access as permitted in C, and as an extension in C++.
  Clang treats each access through a union member expression as an access
  that can alias with all others, in the two languages (section 4.4).
- BRiCk: `unionR cls q (Some idx)` records the active member, and only that
  member has ownership. The rule that changes the active member
  (`union_change` in `logic/layout.v`) is in a comment.
- A C read of `u.y` when `x` is active needs three steps:
  1. Change `primR` at `u.x` into bytes. `primR_to_rawsR` does this if the
     value is not a NaN.
  2. Move the bytes to the pointer of `y`. `ptr_congP` can do this, but it
     needs `type_ptr Tbyte` for the member that is not active. No rule gives
     that fact.
  3. Decode the bytes at the type of `y` and change `unionR`. This rule is
     missing. Bytes after the end of the smaller member are not specified.
- CH2O (section 4) permits this access only through a pointer that was
  computed in place from the union lvalue. A pointer that was stored or passed
  cannot do it. BRiCk pointers have no such mark.
- Proposal: put the rule in the C rule for member access on a union lvalue,
  not in the heap logic as a ghost rule. The C++ logic does not change.
- Open: C code changes the active member in this way and returns to C++ code,
  and the C++ code reads the member. The resources say that the member is
  active. The C++ standard says that it is not.

### 3.3 Effective type and object lifetime

- In C, allocated storage has no type until a store gives it one. A later
  store of a different type changes the type. The pointer value does not
  change and the source has no mark.
- In C++, an object comes from a definition, from `new`, or from implicit
  object creation at specified operations (`malloc`, `memcpy`, and others).
- BRiCk:
  - `type_ptr ty p` is persistent, and `tptsto ty` implies it.
  - Placement `new` gives a new abstract pointer at the same address.
    `provides_storage` relates it to the storage, and `end_provides_storage`
    gives the bytes back.
  - Thus the owner of `tptsto ty` carries the type of an object at a given
    time. `type_ptr` does not.
  - BRiCk has no rule for implicit object creation.
- A ghost rule at the same pointer is unsound. The study of option 2
  ([SkyLabsAI/BRiCk#647](https://github.com/SkyLabsAI/BRiCk/pull/647), note
  `implicit_object_creation.md`) examined the rule
  `p |-> tblockR ty 1$m |-- |={E}=> p |-> anyR ty 1$m`.
  - With the rule, `implicit_destruct_int` and `primR_to_rawsR`, a proof gives
    two types that are not related to one pointer without a program
    operation. It then reads the bytes of one type as the other type.
  - The witness is in
    [SkyLabsAI/auto#854](https://github.com/SkyLabsAI/auto/pull/854)
    (`tests/unsound/conditional/same_ptr_retyping`). The rule is a hypothesis
    of the file. A function `test()` is proved with `\post False`. GCC 14.2
    and Clang 22 at `-O2` return from it.
  - The cause: the raw-byte rules (`primR_to_rawsR`, `decode_int_anyR`, and
    auto's `unaligned_primR_to_*`) use `type_ptr ty p` as the permission to
    read owned bytes as a value of type `ty`. This is sound only while the
    types with a `type_ptr` fact at one pointer are related. BRiCk keeps this
    invariant today, because each rule that gives a type to storage gives a
    new pointer.
  - All other uses of `type_ptr` in BRiCk and auto (alignment, validity,
    non-null, typing of sub-objects) stay sound with two types at one
    pointer. The note of BRiCk#647 has the table.
- For C++ (P0593), no new rule in the logic is necessary. The specification
  of each creating operation gives the created object to the caller, and the
  caller selects the type at the call:
  - `malloc`: `\with ty`, and `anyR ty 1$m` at the returned pointer.
  - `memcpy`: `\with ty`, and a new pointer `p'` with
    `provides_storage dst p' ty`, as a new-expression gives.
  - `free` takes `anyR ty 1$m`. Thus implicit destruction of structs is not
    necessary for C++.
- C cannot use this design as it is. Each point below breaks the invariant.
  Thus each needs a change of the raw-byte rules first.
  1. A store gives allocated storage a new effective type through the same
     pointer value. C has no `std::launder` and no "pointer to the created
     object". The rule `p |-> anyR T1 1$m |-- p |-> anyR T2 1$m` must be a
     part of the weakest precondition of a C assignment to storage without a
     declared type. It must not be a ghost rule.
  2. With rule 1, `type_ptr` facts of types that are not related collect at
     one pointer. The right-to-left direction of the raw-byte rules needs a
     guard that is not `type_ptr`. Two options:
     - a new resource that is not persistent, "the effective type of these
       bytes" (a new heap predicate, thus a high cost);
     - the right-to-left direction becomes a part of the weakest
       precondition of a read or of `memcpy`, and the ghost equivalence stays
       for character types only (the smaller change).
  3. The change of guard must apply to the two languages. C++ code can
     receive a pointer to a block that C code gave more than one effective
     type, and can use the C++ raw-byte rules on it.
  4. Implicit destruction for C structs. This needs the storage that a
     struct object owns, which `tblockR` does not give for class types. A
     rule "for C units only" is not possible: a struct from a shared header
     is the same type in a C++ unit, where it can be a base class or a
     `[[no_unique_address]]` member. An axiom that makes
     `tblockR (Tnamed cls)` equal to `blockR (size_of cls)` for the types
     that C can define is thus an assumption about the C++ ABI (no use of
     the tail padding of such types). The note of BRiCk#647 has the options.
  5. A specification of `memcpy` in terms of bytes (`rawsR`) is correct for
     the two languages. To decode at the destination is the right-to-left
     direction of point 2.
- No change is necessary for access through character types (`rawR`). To make
  a read of a C scalar that is not initialized undefined, as in C++, is sound.

### 3.4 Other differences

| Topic | C | C++ | Effect |
|---|---|---|---|
| Arithmetic on null | `NULL + 0` is undefined before C2y | defined | the C rule is more strict |
| Padding | not specified after a store to the struct | the same in practice | one treatment |
| Bytes of a pointer | a byte copy keeps them | the same | `raw_byte` is abstract; an axiom for pointer encodings is possibly missing |
| `longjmp`, exceptions | `longjmp` is defined in C frames | undefined across destructors that are not trivial; exceptions through C frames are not specified | C specifications need a condition that the callee does not unwind |
| Copy of a struct | fields that are not initialized can be copied | the copy constructor reads each field | specifications can say this with `anyR` |
| Language linkage | not applicable | C and C++ function types are different types | only standard-layout, trivially copyable records must go across |

## 4. Literature

### 4.1 Krebbers, "The C standard formalized in Coq" (CH2O), 2015

A subagent read the text of the thesis. It did not read the related papers.

- Memory is a set of typed trees, one for each variable or allocation, with
  bits at the leaves. A bit is indeterminate, 0, 1, or a part of a pointer.
  Padding is explicit and always indeterminate.
- The effective types are the tags of the unions in the tree. There is no
  separate map of effective types.
- Allocation has a type (`alloc_τ`). `malloc` without a type is future work.
  The thesis suggests a `malloc` object as a union of all types that fit.
- Strict aliasing is a theorem (5.7.2).
- A read can change the active member of a union.
- The common initial sequence rule is not in the model.
- A store of a struct makes the padding indeterminate. A copy by bytes keeps
  the padding.
- A read of an indeterminate byte as `unsigned char` is defined. All other use
  of the result is undefined.
- For an evaluation order that is not specified, the rule for `e1 ⋆ e2`
  divides the precondition with `*`. A store locks the location until the next
  sequence point. This is more strict than C11.
- Not in the model: casts between integers and pointers, bit-fields, floating
  point, `restrict`, `volatile`, variadic functions, concurrency.

### 4.2 Melocoton (OCaml and C), 2023

A subagent read the OOPSLA paper and the two internship reports in full, and
parts of the thesis of Hostert. It did not read the Coq sources.

- Two small languages, each with its own Iris logic. Only the glue code uses
  the two logics.
- A call to a function out of the program does not step. The
  weakest precondition has a parameter Ψ, the specifications of external
  functions as predicate transformers.
- A linking rule: if program 1 satisfies Ψ1 with Ψ2 as assumption, and
  program 2 satisfies Ψ2 with Ψ1 as assumption, the linked program satisfies
  the two. The proof is generic in the language.
- The two languages have different memory models. The bridge needs rules that
  exchange the two views, a state machine for the boundary, a model of the
  garbage collector, and angelic choice. Angelic choice needs transfinite Iris.
- The C of Melocoton has words for memory, and no types, structs, unions,
  provenance or effective types.

For BRiCk: the structure of protocols and linking applies, and `cptrR` with
`wp_fptr` has the role of Ψ. The bridge is not necessary if the two languages
share one heap logic. The work gives no help for section 3. The thesis delays
`longjmp` because it breaks calls that are well-bracketed; C++ exceptions
through C frames are the same type of problem.

### 4.3 Other work

A subagent read the C23 draft N3220, the provenance specification N3005
(TS 6010), the Cerberus notes of 2016, the CN, RefinedC and Hathhorn et al.
papers, clauses of the current C++ draft, P0593R6, P2434R1 and GCC
documentation. Statements about CompCert, VST and the LLVM models are from
memory or from search results.

- **CN** (Pulte et al., POPL 2023) is the nearest work. It has `Owned<ct>`
  with a type and `Block<ct>` for memory that is not initialized. A struct
  resource divides into the members and the padding. CN has no effective types
  and no unions.
- **RefinedC and Caesium** (Sammler et al., PLDI 2021) put layouts in the
  heap, not types. They have less undefined behaviour than ISO C for padding
  and effective types.
- **CompCert and VST** (from memory) have no effective types.
- **The K semantics** (Hathhorn et al., PLDI 2015) and CH2O have effective
  types. K does not record the active member of a union. CH2O does.
- **Cerberus** makes effective types, the copy of padding, reads of memory
  that is not initialized, and union access into options between ISO and
  de facto behaviour.
- **P0593R6** says that implicit object creation "gives the same results as
  C's effective type model in most cases". It does not create objects at each
  access.
- **PNVI-ae-udi** (TS 6010, and P2434R1 for C++) agrees with the casts between
  integers and pointers that BRiCk has.
- The study found no verified semantics for C and C++ together.

### 4.4 How compilers mix the languages

The statements about Clang are from `CodeGenTBAA.cpp` and `CGExpr.cpp` of
LLVM `main`, read on 2026-12-07. The statements about GCC are from
`alias.cc`, `tree.cc`, `tree-ssa-alias.cc`, `tree-ssa-dse.cc`,
`lto/lto-common.cc` and `doc/invoke.texi` of GCC `master`, read on
2026-12-08. No test program was compiled for this section.

Clang and LLVM:

- Clang compiles C and C++ only. Inlining between languages occurs in LLVM,
  on LLVM IR, with link-time optimization (`-flto`). rustc gives the same
  for Rust (`-C linker-plugin-lto`). Without link-time optimization, a call
  to a different translation unit is opaque.
- LLVM IR memory is a sequence of bytes. It has no effective type, no object
  lifetime (but for the lifetime marks of stack slots) and no active union
  member. A type is a property of one load or store.
- Aliasing by type is `!tbaa` metadata on a load or a store. It is a promise
  of the front end about pairs of accesses: two accesses with tags that are
  not compatible do not touch the same bytes. LLVM does not make a state of
  the memory from the tags.
- Clang gives a different root to the tags of C units (`"Simple C/C++ TBAA"`)
  and of C++ units (`"Simple C++ TBAA"`). LLVM assumes that tags with
  different roots can alias. Thus, after inlining, LLVM does no aliasing by
  type between a C access and a C++ access. Aliasing by type between two C
  accesses and between two C++ accesses stays.
- rustc emits no `!tbaa` metadata, because Rust has no aliasing by type.
  Rust accesses are thus compatible with all C and C++ accesses.
- Clang gives the "can alias with all" tag to each access through a union
  member expression, in C and in C++ ("TODO: Support TBAA for unions").
  Thus the C rule for union access (section 3.2) is what Clang implements for
  the two languages.
- Clang emits no code for a placement `new` of a trivial type or for a C
  store that changes the effective type. The promise on pairs of accesses is
  thus more strict than the two standards, which permit a change of type in
  sequence (from memory; not confirmed with a test).

GCC:

- GCC also inlines between languages with `-flto`. Its manual gives an
  example that links C, C++ and Fortran objects. The intermediate language
  (GIMPLE) and the alias analysis are common to all front ends.
- GCC does not keep the languages apart, as Clang does. At link time it
  computes the alias sets again from canonical types (`lto-common.cc`,
  `gimple_canonical_types_compatible_p`):
  - Types that are not C++ class types are compared by structure. Names are
    not used. Thus `struct foo { int a; }` in C and a C++ struct with the
    same structure are one type for aliasing.
  - A C++ class type is identified by its mangled name (the one-definition
    rule), unless a type of a different language has the same structure.
    Then it gets the canonical type of that type. Types in an anonymous
    namespace are always separate.
  - A reference and a pointer are the same. A pointer member of a record
    that is not identified by name is compared as `void *`.
- Thus aliasing by type between a C access and a C++ access stays active
  after inlining, with this relation. `int` and `float` accesses do not
  alias, in whichever language each access is.
- Union access: an access through a member of a union lvalue gets the alias
  set of the union (`ends_tbaa_access_path_p` in `alias.cc`). This code is
  common to the front ends. The manual says that this is the C rule, and an
  extension in C++. An access through a pointer to the member does not get
  this treatment.
- Change of type: the alias analysis has one model for all languages. A
  store gives the memory a new dynamic type, and this is also possible for a
  declared object (comment in `tree-ssa-alias.cc`: "We do not know anything
  about the dynamic type of the decl"). The removal of a store of a value
  that is in memory already examines the alias sets
  (`tree-ssa-dse.cc`), because such a store can change the dynamic type.
  A read must agree with the type of the last store. This is the C rule for
  allocated storage, applied to all memory and to the two languages. It has
  no mark for a placement `new` and needs none.
- `-fstrict-aliasing` is a property of each function. This study did not
  examine inlining between functions with different settings.

- Effect on this study:
  - A program logic at the level of LLVM IR is sound for the two languages,
    but its points-to is for bytes. `tptsto ty`, `type_ptr` and the active
    member of `unionR` have no equivalent there. The C++ specifications of
    BRiCk cannot be stated in it, and the promise of the `!tbaa` tags becomes
    a proof obligation on pairs of accesses, which is not a property of the
    state.
  - The typed points-to of BRiCk is a state-based invariant that implies the
    promise. This is an argument to keep it for the two languages (option 2).
  - The model of GCC is the model of point 1 of section 3.3 (a store gives
    a new type at the same pointer), for the two languages. The witness of
    auto#854 agrees with it: the read does not agree with the last store.
    A heap logic that is sound for GCC thus needs the change of guard of
    point 2 of section 3.3 only if it permits such stores; BRiCk permits
    them today only through a new pointer.
  - Option 1 of section 5: with Clang, it is unsound only for pairs of C
    accesses, because the boundary between the languages is conservative.
    With GCC and `-flto`, it is unsound also for a C access and a C++
    access. Without `-fno-strict-aliasing` for the C units, option 1 thus
    needs a condition on the build.

## 5. The decision that remains

Does C in BRiCk have effective types?

1. **No effective types for C**, as in CN and RefinedC. This is the smallest
   change. It is sound only if verified C units are compiled with
   `-fno-strict-aliasing`. C++ callers continue to assume aliasing by type for
   memory that comes from C.
2. **Effective types through ownership.** `tptsto ty` is the effective type,
   with the rule of section 3.3 for allocated storage. This agrees with ISO C
   and with P0593. It needs the audit of `type_ptr`.

Result of the first study of option 2 (section 3.3, BRiCk#647):

- For C++, option 2 needs no change of the logic: typed specifications of
  `malloc`, `memcpy` and `free`. This is a prototype.
- For C, option 2 needs a change of the guard of the raw-byte rules, for the
  two languages, before the rule for stores. This is not built.
- Option 1 stays possible for C, and is compatible with the C++ result.

### 5.1 The case with strict aliasing

This section assumes that verified C and C++ units are compiled with
aliasing by type (the default at `-O2`), with GCC or Clang, and possibly
with link-time optimization between the languages. Option 1 is then not
available.

What the two compilers assume (section 4.4), as one condition that is
sufficient for the two:

- A read at type `T` agrees with the last store to the same bytes, or `T` is
  a character type.
- GCC permits a store of a different type to give the memory a new type.
  The metadata of Clang does not: it makes a promise about each pair of
  accesses. Thus a logic that is sound for the two compilers must not let a
  store of a scalar type change the type of the memory.
- The two compilers are conservative at a call to `malloc`, `free`,
  `realloc`, `memcpy` or `memmove`, and for an access through a union
  lvalue.

A design that satisfies this condition without a change of the heap logic:

1. Keep the invariant of section 3.3: the types with a `type_ptr` fact at one
   pointer are related. `tptsto ty` is then the effective type, and the
   raw-byte rules stay as they are.
2. C uses the discipline of P0593, not the store rule of ISO C. Allocated
   storage gets its type at `malloc` or `memcpy`, and the proof selects the
   type (the specifications of BRiCk#647). A C store never changes a type.
3. C code continues to use the destination pointer after `memcpy`; it does
   not use a pointer to a created object. Thus C needs a `memcpy`
   specification for a destination that has the type already (`anyR ty` in,
   `primR ty` out, at the same pointer). This keeps the invariant. For
   scalar types the existing rules give it (`implicit_destruct_*`, a copy of
   `rawsR`, `primR_to_rawsR` from right to left at the same type), if the
   value is not a NaN. This is not built.
4. Union access through the union lvalue is a rule of the C member-access
   expression (section 3.2). The two compilers permit it in the two
   languages.
5. The boundary between the languages needs no special rule. A record from a
   shared header has one name, thus one BRiCk type. GCC compares such types
   by structure, which permits more than BRiCk. Clang is conservative.

What this design excludes, as a property of the verified C subset:

- C code that gives allocated storage a new type with a store through the
  same pointer: allocators that give out parts of one block at different
  types (arenas, pools), and buffers that are used again at a different
  type. ISO C permits this code and GCC supports it. This study did not
  confirm that Clang compiles it correctly in all cases.
- Access to a record through a pointer to a different record type with a
  common initial sequence, outside of a union.

Code of this type needs the store rule and the change of guard (section 3.3,
points 1 and 2), or `-fno-strict-aliasing` for its unit with a condition on
the build.

## 6. Open items

- The equivalent of `code_at` for C functions (section 2.3).
- Names of `extern "C"` declarations and of anonymous records in the two
  front ends.
- Union access across the language boundary (section 3.2). Clang
  and GCC permit it through the union lvalue in the two languages
  (section 4.4).
- The guard of the right-to-left raw-byte rules (section 3.3, point 2).
- The size of the storage of a C struct, for implicit destruction
  (section 3.3, point 4).
- Allocators that select the type after the call to `malloc` (arenas),
  `calloc`, `realloc`, `std::start_lifetime_as`.
- An axiom for the byte encoding of pointers.
- The treatment of padding after a store of a struct, compared with
  `struct_padding`.
- A condition in C specifications that the callee does not unwind.
