# Names of C++ entities

Claude and Codex wrote this file.

A full name identifies an entity in a translation unit. BRiCk represents it with the type
`name` in `syntax/core.v`. Function names follow the C++ notion of a
[signature](https://eel.is/c++draft/defns.signature). See also
[BRiCk#634](https://github.com/SkyLabsAI/BRiCk/issues/634).

## Paths and signatures

An `atomic_name` is one component of a path. It contains no types. For example, the path
`C::f` ends in `Nid "f"`. The full name `C::f(int) const` is `Nfunction n s`, where `n` is
that path and `s` is the signature. A full name can itself be a scope, as in `f(int)::L`.

The signature records the parameter types without their outer cv-qualifiers, whether the
function is variadic, and its cv- and ref-qualifiers. A conversion function also records
the target type, including its cv-qualifiers. A function template records the kinds of its
template parameters and its return type, except that a constructor has no return type.

A destructor has no signature in its name. A function or variable with C linkage has
neither a namespace nor a signature in its name. When the function serves as a scope,
`SigC` distinguishes a local class `extern "C" f::L` from a namespace member `f::L`.

## Templates

An instance of a function template has the signature **of the template**. For example,
`template <class> std::swap<int>($0&, $0&) -> void` has argument `int` in `Ninst`.
In the signature, `$0` denotes the first template parameter (`Tparam "0"`). The same
numbering applies to value parameters (`Eparam`) and template parameters that take
templates as arguments (`Atemplate_param`). Parameters of an enclosing class template
keep their C++ identifiers. No C++ identifier starts with a digit, so substitution
can replace those identifiers while leaving the numbered parameters unchanged.
To test whether an instance depends on a template parameter, BRiCk checks the scope
and the arguments.

A partial specialization of a class or variable template has its own pattern. For example,
`minstances` maps `P<int*>` to `P<$T*>` with argument `int` when Clang selects the pointer
pattern. Constraints give the pattern a key, which also occurs in the names of its members.

## Keys

When the structured name `n` loses information, `Nkeyed n key` includes a key in braces.
For a function or variable the key is Clang's mangled symbol. For a class or enum it is
Clang's mangled type name. A template pattern has no symbol, so its key is the declaration
as Clang prints it. A key can occur in a scope, as in `Tag<void(*)()>{3TagIPDoFvvEE}::m(int)`.

A type that loses its dependence during canonicalization needs a key. For an
instantiation-dependent expression, `cpp2v` uses a key unless `isFaithful` recognizes the
expression and its operands. For example, `X<T>::value` needs no key, but a dependent
call `f(t)` does. Clang can give the same expression different trees in different units.
For example, a visible `operator+` can turn a dependent addition into a call.

In a name, `cpp2v` replaces an expression that needs a key with `Eunsupported "expression" Tauto`.
Its text is `?`. The key identifies the entity. For example, the full name of the
`int` instance of `template<class T> auto f(T x) -> decltype(x + 1)` is
`template <class> f<int>($0) -> decltype((?)){_Z1fIiEDTplfp_Li1EET_}`.
The parentheses distinguish `Tdecltype` (`decltype((?))`) from `Texprtype` (`decltype(?)`).
A direct reference to a function parameter in `decltype(x)` or `decltype((x))` keeps
the parameter index and needs no key.

## Unnamed entities and unit ids

A closure in the initializer of a namespace variable `x` has a name such as `x::@0`.
A closure without an owning variable and an unnamed class or enum without another
name use `Nanon i`. The index counts earlier anonymous declarations in the same
context, across all blocks of a reopened namespace. A closure in a class template
pattern uses its index in the class. If an instantiated declaration is absent from
its context, its name also has a key.

`Nstatic u c` identifies component `c` in unit `u`. An index at global or namespace
scope depends on the included headers, so it always carries this mark. For example,
`N::[]@0` becomes `N::[a.cpp]@0` with `cpp2v --unit-id a.cpp`.

With a unit id, `cpp2v` also marks the outermost component with internal linkage,
even in headers. For example, `static inline int h()` becomes `[a.cpp]h()`, and a
function `f` in an unnamed namespace becomes `[a.cpp](anonymous namespace)::f()`.
`link_check` accepts two units with distinct ids that each have a copy. Without ids, it reports
`Linternal_shared`.

## Text and lookups

In `syntax/name_notation/`, `print_name n` returns `Some s` only if parsing `s`
gives back `n` (`print_name_roundtrip`). When it returns `None`, Rocq shows the
constructors. See [Names without a text](pr-795.md#names-without-a-text).

A lookup in a translation unit tries the full name first. A short name
(`syntax/short_name.v`) omits the unit id and the entity's key. For a function
template instance it uses the declared parameter types, as in
`std::swap<int>(int&, int&)`. The short name of `N::[a.cpp]@0` is `N::[]@0`.
A short name must identify a single entity. A specification found by short name
refers to the full name in that unit.

## Checks

Within a unit, `cpp2v` checks the canonical declaration for each `Dlink` or `Dtype_link`.
If distinct entities have the same full name and the same symbol or type key, it appends
`.collision` to the second symbol or type key. The parser drops a symbol if its name
maps to different symbols or contains an unsupported part outside a keyed name.
It marks a type with conflicting type keys as unsupported.

Tests and clients use `mangle.report` to check mangled symbols against Clang's output.
For a keyed name it compares the key directly. Otherwise it computes the Itanium name
and allows extra bytes for internal linkage, ABI tags and constraints. `Verified` means
the comparison succeeds. `Unverified` means the mangler lacks information, such as
the parameter type of a declaration argument of a class template. `Wrong` reports
a mismatch, which can also indicate a bug in the mangler. The `cpp2v` tests require
zero mismatches. The verdict never changes the unit.

Across units, `link_check` compares complete symbols for names with external linkage.
It reports shared names with internal linkage and shared types whose path contains
an unmarked unnamed namespace or an empty unit id. It does not compare type keys
across units. See [Trusted](pr-795.md#trusted).
