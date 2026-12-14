# Changelog

### How to use

This document is a best-effort that tracks breaking changes to the code base.

When adding a new entry, add it to the **top** of the list with the date.
When a release occurs, change the `Since Last Release` heading to the name
of the release, and introduce a new heading.

## Since Last Release

2026.12.10: `CPP_LOGIC` has the `Rep` `reference_toR` in place of the `mpred`
`reference_to`. The `mpred` `reference_to ty p` is now a sealed definition
(`mlock`) in `pred.v`, `p |-> reference_toR ty`; use `reference_to.unlock` to
unfold it. Every old law of `reference_to` is a lemma with the same name and
statement (`has_type_ref'`, `reference_to_erase`, `reference_to_intro`,
`reference_to_elim`, `_at_tptstoR_reference_to`, `reference_to_knowledge`,
`reference_to_timeless`). The laws of `CPP_LOGIC` are `reference_toR_knowledge`,
`reference_toR_timeless`, `reference_toR_erase`, `tptstoR_reference_toR` on the
`Rep`, and `_at_has_type_ref'`, `_at_has_type_rv_ref'`,
`_at_reference_toR_intro`, `_at_reference_toR_elim` on `p |-> reference_toR ty`.
The sealed definition `reference_toR` in `heap_pred/prim.v` and
`reference_toR.unlock` are gone; `reference_to.unlock` replaces the latter.

2026.12.10: `CPP_LOGIC` has the `Rep` `type_ptrR` in place of the `mpred`
`type_ptr`. The `mpred` `type_ptr ty p` is now a sealed definition (`mlock`)
in `pred.v`, `p |-> type_ptrR ty`; use `type_ptr.unlock` to unfold it. Every
old law of `type_ptr` is a lemma with the same name and statement
(`type_ptr_erase`, `type_ptr_aligned_pure`, `type_ptr_strict_valid`,
`type_ptr_obj_repr`, `_at_structR_type_ptr_observe`, `type_ptr_o_base` in the
module `VALID_PTR`, ...). `ptr_congP` is a definition after the module
declarations, with the lemma `_at_tptstoR_ptr_congP_transport`. The laws of
`CPP_LOGIC` are on the `Rep` (`type_ptrR_erase`, `type_ptrR_svalidR`,
`tptstoR_type_ptrR`, `structR_type_ptr_observe`, `unionR_type_ptr_observe`) or
on `p |-> type_ptrR ty` with the prefix `_at_` (`_at_type_ptrR_aligned_pure`,
`_at_type_ptrR_valid_plus_one`, ...). The `Rep` laws of `VALID_PTR_AXIOMS` are
`_at_type_ptrR_o_base`, `_at_type_ptrR_o_field_type_ptrR` and
`_at_type_ptrR_o_sub`. The sealed definition `type_ptrR` in `heap_pred/valid.v`
and `type_ptrR_eq` are gone.

2026.12.10: `CPP_LOGIC` has the `Rep` `_validR` in place of the `mpred`
`_valid_ptr`. The notations `validR` and `svalidR` are `_validR Relaxed` and
`_validR Strict`; the sealed definitions in `heap_pred/valid.v` are gone. The
`mpred` `_valid_ptr` (and `valid_ptr`, `strict_valid_ptr`) is now a sealed
definition (`mlock`) in `pred.v`, `p |-> _validR vt`; use `_valid_ptr.unlock`
to unfold it. Every old law of `_valid_ptr` is a lemma with the same name and
statement (`valid_ptr_nullptr`, `strict_valid_valid`, `valid_ptr_alloc_id`, ...;
the laws of `VALID_PTR_AXIOMS` are in the module `VALID_PTR`). The laws of
`CPP_LOGIC` are on the `Rep` (`_validR_persistent`, `svalidR_validR`,
`func_atR_svalidR`, `derivationR_strict_valid`) or on `p |-> ...` with the
prefix `_at_` (`_at_validR_nullptr`, `_at_validR_alloc_id`, `_at_has_type_ptr'`,
...). The `Rep` laws of `VALID_PTR_AXIOMS` are in `VALID_PTR_REP`. The lemmas
`validR_eq` and `svalidR_eq` are gone.

2026.12.10: `CPP_LOGIC` has the `Rep`s `func_atR`, `method_atR`, `ctor_atR`
and `dtor_atR` in place of the `mpred`s `code_at`, `method_at`, `ctor_at` and
`dtor_at`. Write `p |-> func_atR f` where `code_at f p` was. The laws are on
the `Rep`: `func_atR_persistent`, `_affine`, `_timeless`, `func_atR_live`
(was `code_at_live`) and `func_atR_mono` (was `code_at_mono`, no pointer
argument). The laws on the pointer, because `strict_valid_ptr` is an `mpred`,
are `_at_func_atR_strict_valid` (was `code_at_strict_valid`) and
`_at_func_atR_valid` (was `code_at_valid`). The axioms of `compile.v` are
`_at_func_atR_ok` (was `code_at_ok`) with `p |-> func_atR f` as premise. The
same holds for `method`, `ctor` and `dtor`. `denoteSymbol` uses `func_atR f`
without `as_Rep`. The model supplies the four `Rep`s as definitions.

2026.12.10: `CPP_LOGIC` has the `Rep` `liveR` in place of the `mpred`
`live_ptr`. Write `p |-> liveR` where `live_ptr p` was. The laws are
`_at_liveR_nullptr` (was `nullptr_live`), `tptstoR_live`, `structR_live` and
`unionR_live` (were `tptsto_live`, `struct_padding_live`, `union_padding_live`),
and `code_at_live` and its siblings with `p |-> liveR` on the right.
`LiveRep R` is now `R ⊢ <absorb> liveR`. `live_ptr_offset` is
`_at_liveR_offset`, `live_ptr_offset_valid` is `_at_liveR_offset_valid` and
`live_has_alloc_id` is `_at_liveR_has_alloc_id`. The lemma `_at_liveR` unfolds
`liveR`. The model supplies `liveR` (a definition) and the laws.

2026.12.11: `CPP_LOGIC` has the `Rep`s `structR` and `unionR` in place of the
`mpred`s `struct_padding` and `union_padding`. Write `p |-> structR cls q`
where `struct_padding p cls q` was, and `p |-> unionR cls q i` where
`union_padding p cls q i` was. The definitions `structR` and `unionR` of
`heap_pred` and their `unlock` lemmas are removed. The laws are on the `Rep`
(`structR_timeless`, `structR_fractional`, `structR_frac_valid`,
`union_timeless`, `union_fractional`, `union_frac_valid`, `unionR_agree`),
or on the pointer when they need `type_ptr`: `_at_structR_type_ptr_observe`
(was `struct_padding_type_ptr_observe`) and `_at_unionR_type_ptr_observe`
(was `union_padding_type_ptr_observe`).

2026.12.11: `CPP_LOGIC` has the `Rep` `derivationR` in place of the `mpred`
`mdc_path`. Write `p |-> derivationR cls mdc q` where `mdc_path cls mdc q p`
was. `derivationR.unlock` is removed. The laws are `derivationR_timeless`,
`derivationR_cfractional`, `derivationR_cfrac_valid`, `derivationR_agree`,
`derivationR_forget` and `derivationR_not_null` (were `mdc_path_*`), and
`_at_derivationR_strict_valid` (was `mdc_path_strict_valid`).

2026.12.11: `CPP_LOGIC` has the `Rep` `tptstoR` in place of the `mpred`
`tptsto`. Write `p |-> tptstoR ty q v` where `tptsto ty q p v` was. The laws
on the `Rep` keep the names of the old instances of `tptstoR`, except
`tptstoR_agree` (was `tptstoR_observe_agree`) and `tptstoR_cfrac_valid` (was
`tptstoR_observe_cfrac_valid`). The laws on the pointer are
`_at_tptstoR_reference_to`, `_at_tptstoR_realigned`,
`_at_tptstoR_same_address_frac`, `_at_tptstoR_type_ptr` and
`_at_tptstoR_ptr_congP_transport` (were `tptsto_*`). `_at_tptstoR_type_ptr` is
not an instance; `tptstoR_type_ptrR` is. The axiom `tptsto_nonnull` is now the
lemma `_at_tptstoR_nonnull`. `tptsto_disjoint` and `tptsto_same_address_excl`
are `tptstoR_disjoint` and `_at_tptstoR_same_address_excl`. The accessors
`*_tptsto_acc` are `*_tptstoR_acc`. `_at_tptstoR`, `tptstoR_tptsto_acc` and
`tptstoR.unlock` are removed.

2026.12.11: `Rep` and its theory are generic in the pointer interface.
`rep_defs.v` has the module type `REP_DEFS` and `rep.v` has the module type
`REP_THEORY`; `CPP_LOGIC` takes the definitions of `Rep` as a parameter. The
instances for the axiomatic pointers are the exported modules `rep_defs.REP`
and `rep.RT`. Short names do not change. Qualified names gain the module name:
`rep_defs.INTERNAL` is `rep_defs.REP.INTERNAL`.

2026.12.02: `CPP_LOGIC` has a new axiom, `tptsto_same_address_frac`: two
`tptsto` facts at the same address have fractions that add up to at most 1.
Models of `CPP_LOGIC` must supply it. The lemma `tptsto_same_address_excl`
derives `False` from full mutable ownership.

2026.12.02: the liveness clause of `ptr_comparable_def` is now
`<absorb> live_ptr p1 ∧ <absorb> live_ptr p2` (was `live_ptr p1 ∧ live_ptr p2`).
Proofs that unfold `ptr_comparable_def` must introduce `<absorb>`. In an
affine logic, the two forms are equivalent.

2026.12.02: `CPP_LOGIC` has two new axioms, `struct_padding_live` and
`union_padding_live`: ownership of the padding of an aggregate gives
`live_ptr p ** True`, like `tptsto_live`. Models of `CPP_LOGIC` must supply
them. The new class `LiveRep R` (`logic/heap_pred/live.v`) gives
`<absorb> live_ptr p` from `p |-> R`, with instances for the core `Rep`s.

2026.12.01: The sizes of integer ranks come from the ABI (for 32-bit targets,
SkyLabsAI/BRiCk#595). `abi.t` has the size of `long` and the ranks of
`size_t` and `ptrdiff_t`. `int_rank.bitsize`, `bytesN`, `bitsN` and their
notations take the ABI as first argument. A client with a concrete
translation unit `tu` uses `abi tu`, which computes. The rules of BRiCk are
for an abstract `genv` σ and use `genv_abi σ`.
`GlobDecl_size_of`, `GlobDecl_align_of`, `GlobDecl_valid_align_of`,
`float_bits_compatible`, `bitfield_expr.info_ok`, `std_initlist_ctor(_of)`
and `delete_operator.type_for`/`classify` also take the ABI. The notations
`Tsize_t` and `Tptrdiff_t` are removed: use `abi.size_t_type` and
`abi.ptrdiff_t_type`. A pointer difference now has the type `ptrdiff_t` of
the ABI (`long` on x86_64 and aarch64 Linux), not `long long`. The template
parser gives an unresolved type to a pointer difference without a type.
`genv_abi_tu` gives `genv_abi σ = abi tu` from `tu ⊧ σ`.
`has_type_prop_bswap64_long` becomes `has_type_prop_bswap_long`.

2026.11.25: cpp2v keeps `[[clang::trivial_abi]]` classes with bit-fields
`Dunsupported`, instead of exposing them as opaque records. Their argument
lifetime is unsupported even when their field layout is hidden.

2026.11.24: `global_ptr_nonnull`, `global_ptr_nonnull_aid` and
`global_ptr_nonnull_addr` (and `_global_nonnull`) now require
`defines_symbol tu o = true`: the translation unit defines the symbol, rather
than only declaring it. An undefined weak symbol is at address 0. The new
`_global_nonnull_defined` takes the definition from a `tu ⊧ σ`, by
`sub_module_defines_symbol`.

2026.11.24: cpp2v prints three constructs whose attributes BRiCk does not
model as unsupported, instead of dropping the attribute: a statement that
declares a local variable with `__attribute__((cleanup(f)))` is
`Sunsupported`; a reference to a `weak`, `weakref` or `weak_import` variable
or function that the translation unit does not define is `Eunsupported` (the
linker may resolve it to address 0, while `global_ptr_nonnull` makes every
global non-null); and a `[[clang::trivial_abi]]` class is `Dunsupported`
(its callee destroys by-value parameters). Proofs about such code no longer
go through.

2026.11.24: `VarDecl` has a new constructor `Dvla_bounds (bounds : list Expr)`:
a declaration of a variably modified type (GNU variable-length arrays in C++)
that declares no object. It evaluates the array bounds in order, and each must
be greater than zero (`wp_vla_bounds` in `logic/stmt.v`). cpp2v prints it for
a typedef or alias declaration of such a type (`typedef int A[n];`) and, as
the first statement of the body, for the parameters of a function
(`int f(int n, int a[n])`); it used to drop these bounds. Code that matches on
`VarDecl` needs a case, and proofs of such functions get the obligation
`0 < n` for each bound. The declaration of a local variable of such a type
(`int (*p)[n];`) is preceded by a `Dvla_bounds` in its `Sdecl`. A condition
variable of, and an explicit cast to, a variably modified type whose bounds
are evaluated there are printed as unsupported. Variable-length arrays
themselves (`int a[n];`) are printed as before.

2026.11.24: cpp2v prints C++ assumptions as unsupported: `[[assume(e)]];`
(also `__attribute__((assume(e)));`) as `Sunsupported`, and `__builtin_assume(e)`
as `Eunsupported`. The attribute forms used to print as `Sattr ["assume"] Sskip`,
which the logic skips, although a false assumption is undefined behaviour.
Proofs about such code, which were unsound, no longer go through. More
generally, a statement prints as `Sattr` only when all its attributes are
hints or diagnostics (`likely`, `fallthrough`, loop hints, ...); any other
statement attribute makes the statement `Sunsupported`. That includes
`#pragma clang loop vectorize(assume_safety)` and `[[clang::musttail]]`
(`__attribute__((musttail))`), which ends the lifetime of the caller's locals
before the call; code that uses `musttail` must drop it to be verified.

2026.11.21: `translation_unit` has a new field `dropped_symbols : list name`,
the names of the symbols that `cpp.prog` dropped (see below). `sub_module`
ignores it. Code that calls `makeTranslationUnit` positionally needs an extra
argument, usually `[]`. `supported.report.all` lists each dropped symbol as
"unsupported", with the gap "name may denote several entities", and
`supported.report.run` gives that verdict, rather than "missing", to a root
that resolves to a dropped symbol: by its printed name (as `all` prints it),
or by parsing to a name that agrees with it outside its unsupported parts
(e.g. `f(long double*)` for `f(?Builtin long double*)`).

2026.11.20: parser.v drops every symbol, and makes every type
`Gunsupported`, whose name contains an unsupported atom (`has_unsupportedN`),
such as `?record` for an unnamed struct or lambda closure at global scope, or
`Aunsupported` for a floating-point template argument. Such a name may denote
several entities, and their equal definitions used to merge into one global.
Proofs about these entities, which were unsound, no longer go through. This includes names
that mention an unsupported type such as `Tunsupported "Builtin long double"`,
e.g. functions taking `long double` and libstdc++'s `long double`
instantiations: `cpp.spec` finds no symbol for them.

2026.11.19: Records with bit-fields become *opaque records*
([#307](https://github.com/SkyLabsAI/BRiCk/issues/307)).
- `GlobDecl` has a new constructor `Gopaque (_ : Opaque)`, and the parser a new
  declaration `Dopaque`. An `Opaque` carries the record's size, alignment,
  destructor, trivial destructibility, `operator delete`, and the reason its
  body is not modeled, but no members or bases. Exhaustive matches on
  `GlobDecl` need a new case.
- cpp2v emits `Dopaque` instead of `Dunsupported` for a complete C++ record
  with a bit-field and no virtual base. Such a type has a `size_of` and an
  `align_of`, is a `complete_type`, and is destroyed by calling its destructor;
  previously it had no size, was not a complete type, and could
  not be passed by value or destroyed.
- `supported.check` accepts a translation unit with an opaque record.
  `supported.report` lists it as a `partial` gap, and member access into it as
  `unsupported`.

2026.11.19: `wp_method` of a union's defaulted copy/move assignment operator
is now a disjunction: the existing copy (`anyR` of the destination plus
`wp_union_copy`) or, when the source reference is `this` itself,
self-assignment (`wp_union_self_copy` in `logic/func.v`), which takes full
ownership of the union's active member as raw bytes (`unionR`, `rawsR`) and
gives it back unchanged. Proofs of such copies now pick a disjunct first.

2026.11.05: Add Clang 23 support for the `cpp2v` binary.

2026.10.29: C++ name/type notation now parses and prints array declarators
with C++ precedence and dimension order ([#448](https://github.com/SkyLabsAI/BRiCk/issues/448),
[#453](https://github.com/SkyLabsAI/BRiCk/pull/453)).
- Array references use `int(&)[3]`; the malformed `int[3]&` spelling is rejected.
  Update affected `%cpp_name` and `%cpp_type` literals to the valid spelling.
- Multidimensional arrays use outermost-first dimensions: `int[5][10]` means
  five arrays of ten integers. Literals that relied on the previous reversed
  order must reverse their dimensions to preserve their intended type; for
  example, two zero-length byte arrays are now `unsigned char[2][0]`.
- Omitted array bounds are allowed only for the outermost dimension of each
  array type: `int[][3][4]` is valid, while `int[][][4]` is rejected. Pointers
  to unknown-bound arrays, including arrays of such pointers, remain supported.

2026.10.27: cpp2v prints a union's defaulted copy/move constructors and
copy/move assignment operators as `Defaulted` instead of clang's AST body
(empty, resp. `return *this;`: clang's code generator performs the copy at the
call site, so executing that body copied nothing). `wp_ctor` and `wp_method`
give these members the meaning of copying the object representation
(`wp_union_copy` in `logic/func.v`): the source's active member and its raw
bytes (`unionR`, `rawsR`) become the destination's; the byte list has exactly
the member's `size_of`. Proofs about such copies must now supply the source as
raw bytes (`primR_to_rawsR`) and the destination as `anyR` (assignment) or
`tblockR` (construction). Unions with a `[[no_unique_address]]` member are
excluded: their copy/move operations get no body, because the member's
`size_of` can exceed the bytes clang copies.

2026.10.19: cpp2v puts template patterns reached outside their template (e.g.
local types in out-of-line member definitions of class templates, or
out-of-line static data members of class templates) in the template part of
the AST instead of the static one. The static part of a translation unit no
longer depends on `--no-templates`, so units generated with and without
templates are `sub_module`s of each other.

2026.10.13: `Egnu_null t` (GNU `__null`, i.e. `NULL` in GNU C++) is now
`Eint 0 t` instead of `Ecast (Cptr2int t) Enull`, which had no semantics, so
every use of `NULL` was unprovable.

2026.07.29: Add support for clang's `CXXStdInitializerListExpr`, i.e. the
implicit construction of a `std::initializer_list<E>` from a braced-init-list
(<http://eel.is/c++draft/dcl.init.list#5>).
- New `Expr` constructor `Einitlist_std (backing : Expr) (t : type)`. Downstream
  exhaustive matches over `Expr` need a new case.
- `wp_init_initlist_std` reduces it to the `std::initializer_list` constructor
  named by `std_initlist_ctor` (`lang/cpp/syntax/types.v`), following
  `wp_init_binop_spaceship`. The representation of the resulting object belongs
  to whoever specifies that constructor; see `brick-libcpp`.
- The lifetime-extended case, e.g. `std::initializer_list<int> il = {1,2,3};`,
  is still unsupported because it requires scope-extruded temporaries.

2025.03.20: Change global prefix `bedrock.xxx` to `bluerock.xxx`
- See `scripts/fm-refactorings/bedrock-bluerock.sh`

2025.03.17: Split the C++ program logic BRiCk from the BlueRock prelude (`rocq-skylabs-prelude`) and Iris extensions (`rocq-skylabs-iris`).
- See `scripts/fm-refactorings/split-brick.sh`


