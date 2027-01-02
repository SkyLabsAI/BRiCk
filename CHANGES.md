# Changelog

### How to use

This document is a best-effort that tracks breaking changes to the code base.

When adding a new entry, add it to the **top** of the list with the date.
When a release occurs, change the `Since Last Release` heading to the name
of the release, and introduce a new heading.

## Since Last Release

2027.01.02: [Names of C++ entities](rocq-skylabs-brick/agent-docs/names.md).
The signature of a function is part of the full name. An atomic name contains
no types.

| Before | Now |
| --- | --- |
| `s .:: Nfunction q "f" ts` | `Nfunction (s .:: Nid "f") (signature.qual q ts)` |
| `s .:: Nctor ts` | `Nfunction (s .:: Nctor) (signature.plain ts)` |
| `s .:: Nop q o ts` | `Nfunction (s .:: Nop o) (signature.qual q ts)` |
| `s .:: Nop_conv q t` | `Nfunction (s .:: Nop_conv) (signature.conv q t)` |
| `N::@i` | `N::[]@i` or `N::[a.cpp]@i` with `--unit-id a.cpp` |

- An instance of a function template uses the signature of the template.
  The full name includes the template parameter kinds and, except for constructors,
  the return type. For example, `template <class> std::swap<int>($0&, $0&) -> void`
  uses `$0` for the first template parameter. Lookups also accept the short name
  `std::swap<int>(int&, int&)` when it identifies a single entity.
- `f(int, ...)` and `f(int)` have different names.
- When the structured name loses information, `Nkeyed n key` adds the mangled
  name of the entity or the declaration of a template pattern. For example,
  `void f(void (*)() noexcept)` has the full name `f(void(*)()){_Z1fPDoFvvE}`.
  An instantiation-dependent expression that needs a key has the text `?`.
  Use the full name including `{key}` to specify one instance.
- `cpp2v` prints partial specializations of class and variable templates as
  separate patterns.
- `operator const int()` and `operator int()` have different names, and the text
  `S::operator const C()` is a conversion to `const C`.
- A function or variable with C linkage has no namespace in its name.
  For a local class `L` of a function `f` with C linkage, use `extern "C" f::L::g()`
  to look up its member `g`. The name `f::L::g()` refers to a different scope.
- The first closure in the initializer of a namespace variable `x` is `x::@0`.
  At global or namespace scope, a closure without an owning variable and
  an unnamed class or enum without a stable name use an index across all
  blocks of the namespace. The index depends on the included headers, so
  it carries the unit id even in a header.
- When the operand type of `typeid` loses information such as a nested
  `__restrict`, `cpp2v` prints the expression as unsupported.
- Tests and clients use `mangle.report` to compare Itanium names with Clang's
  symbols. This check leaves the unit unchanged. The parser drops a symbol if
  its name maps to different symbols or has an unsupported part outside a keyed name.
- With `cpp2v --unit-id a.cpp`, `static int s(int)` is `[a.cpp]s(int)`, even
  in a header. With distinct unit ids, `link_check` accepts separate copies
  of internal functions, variables and types in a shared header.

2027.01.01: `cpp2v` prints each temporary that a declaration keeps alive
([class.temporary]/6), for example the one in `const S &s = S{6};`, as the new
expression `Eextended_temp e vc owner`. Before, it printed `Eunsupported
"MaterializeTemporaryExpr"`. `owner` says what destroys the temporary: a
variable with automatic, static or thread storage duration
(`temp_owner.Automatic`, `temp_owner.Static`, `temp_owner.Thread`), or
`temp_owner.Member` for a temporary of a default member initializer when Clang
does not record the variable of that use. The logic has no rule for the node
yet, so proofs that reach it are stuck, and `supported.v` reports it as
unsupported in the body of a function. Functions that match on all
constructors of `Expr` need a new case.

The alignment of these temporaries is checked as for `Ematerialize_temp`. `cpp2v`
also accepts some references to over-aligned class types that it printed as
unsupported before, for example through a default member initializer.

2027.01.01: `cpp2v` prints the class of a pointer to member as the class that the
type has in C++, not as the program wrote it. For a member `x` of a base class `B`
of `D`, the type of `&D::x` is `int B::*` ([expr.unary.op]/3), thus `auto pm = &D::x;`
declares `pm` at `Tmember_pointer "B" Tint`. Before, with Clang 21 and later, it was
`Tmember_pointer "D" Tint`. After `typedef const S CS;`, the type `int CS::*` is
`Tmember_pointer "S" Tint`. Before, the class had the qualifier `const`.
In a template, a class that depends on a template parameter stays as written.

2026.12.30: `cpp2v` prints a `case` or `default` label that comes after another label
or an attribute as an item of the body of the `switch`. For example, the body of
`switch (e) { L: case 0: int x; x = 2; }` starts with `Scase (Exact 0)` and
`Slabeled "L" (Sdecl [Dvar "x" Tint None])`, as for `case 0: L: int x;`. Before, it
started with `Slabeled "L" (Sseq [Scase (Exact 0); Sdecl [Dvar "x" Tint None]])`:
this block is not in the program, and it ended the scope of `x` too early. The
rule `wp_switch` and the support report rejected such a `switch`, and now accept
it.

2026.12.30: The size of a pointer to a member depends on the type of the member,
as in Clang for the Itanium C++ ABI: `size_of σ (Tmember_pointer cls ty)` is the
size of `ptrdiff_t` for a data member (8 bytes on x86_64 Linux), and two times
this size for a member function (16 bytes). Before, all pointers to members had
one size, and `sizeof(int C::*) == sizeof(void (C::*)())` had a proof. In a
template, the size is `None` if BRiCk sees that `ty` can be a function type, for
example in `T C::*`.

The sizes come from the ABI record: `abi.member_pointer_bitsize info ty`. The
field `member_pointer_bitsize` of `genv` and `member_pointer_bitsize_le` are
removed, thus `{| genv_tu := tu |}` is a complete `genv`.
`member_pointer_bitsize σ ty` and `member_pointer_size σ ty` take the type of the
member and return an `option`. `size_of_member_pointer` and the `SizeOf` instance
for `Tmember_pointer` take the ABI from `GenvAbi`. `cpp2v` refuses targets that
do not use the Itanium C++ ABI, and with only `--templates` it now does all checks
of the target. For a C++23 explicit object member function, `cpp2v` prints `&C::f`
as the address of a function, not as an `Eglobal_member`.

2026.12.30: `cpp2v` prints `return x;` as `Sreturn_nrvo`, for an automatic
variable `x` of the returned class, also if the initialization of the returned
object calls no copy or move constructor. Examples are an instance of a
constructor template, as `template <class U> S(U &&)`, and the conversion through
another class, as with `std::auto_ptr`. Clang and GCC elide this call. Before,
these returns were `Sreturn_val`, and a proof had to run the constructor: a
false specification could have a proof. A proof must now also cover the execution
without the constructor. `return {x};` and `return {x, 1};` are now `Sreturn_val`:
this initialization is never elided. Before, they were `Sreturn_nrvo` if they
call a copy or move constructor. `Ethrow` names the variable of `throw x;` in the
same cases as `Sreturn_nrvo`, but not if an enclosing try-block does not contain
the declaration of `x`.

2026.12.29: `normalize_type` keeps the cv-qualifiers of a pointer to member.
Before, `M const **` and `M **` with `using M = int S::*;` became the same type.
`cpp2v` normalizes function types and the parameter types in names. Thus:
- Two overloads that differ only in such a qualifier have different names.
  Before, the parser dropped both functions.
- Two instances of a template that differ only in such a qualifier, for example
  `X<void(M const *)>` and `X<void(M *)>`, are different types. Before, the
  parser made their common name a `Gunsupported` type.
- The name of a function with such a parameter changes: use
  `"h(int S::* const**)"` in place of `"h(int S::***)"`.

The printer of names puts the cv-qualifiers of a pointer to member after `::*`.
Before, `int S::* const` was printed as `const int S::*`, which is a different
type.

`type_of` and `valcat_of` (`syntax/typing.v`) support more expressions:
- Member accesses and calls through a prvalue of type `T *const`, for example
  `p()->n` with `S *const p();`.
- Calls through a cast to an rvalue reference to a function type, for example
  `static_cast<F &&>(f)(1)`. The cast has the declaration type `Tref F`, not
  `Trv_ref F`.

2026.12.29: `cpp2v` prints a class or array prvalue of a typedef that lowers the
alignment, if it initializes an object which the program has and which has the
natural alignment. For example, with
`typedef S U __attribute__((aligned(1)));`, these are `S s = U{7};` and
`return U{7};` in a function that returns an `S`. Before, each such prvalue was
`Eunsupported`. Temporaries, discarded values, arguments, and the initializers of
structured bindings, `[[no_unique_address]]` members and base classes stay
`Eunsupported`. The operand of `sizeof` needs no object, and is printed.

2026.12.29: `cpp2v` refuses a function with a parameter or a result that is a
reference to a type with less than its natural alignment, such as `const I1 &`
with `typedef int I1 __attribute__((aligned(1)));`. The function is
`Dunsupported`. A call to it, a use of its name, and a call where the callee is
a pointer of such a type are `Eunsupported`. Clang assumes the natural alignment
of `int` for the reference, and GCC does not, so false specifications had
proofs. This also refuses calls where the object has the natural alignment.
Pointers to these typedefs, and other references to them, stay supported. To
verify such a function, change its parameter to `const int &` or `int`.

2026.12.29: `cpp2v` checks the alignment in a default member initializer, a braced
initializer, and the initializer of a member of a union or of an anonymous
struct. For example, with `typedef int I64 __attribute__((aligned(64)));` and an
`int` variable `k`, the initializers in `I64 *p{&k};` and
`struct S { I64 &r = k; };` now have the no-op cast that asks for a proof of the
alignment, as `I64 *p = &k;` had. Before, false specifications had proofs. The
type of a packed member `I64 *p` now keeps the alignment of the pointee,
`Trealigned 1 (Tptr (Trealigned 64 Tint))`. If the declarations of a function
have different alignments in its type, a use of its name other than a direct
call can now be `Eunsupported`.

2026.12.29: The traversals in `syntax/mtraverse.v` keep the cv-qualifiers of the
return type of a function type, and remove only the outer ones of its parameters
([dcl.fct]): `const int()` and `int()` are different types. Before,
`dealias.resolveValue` gave the overload `k(const int (*)())` the name
`k(int (*)())` of another overload, and `dealias.resolveT` gave
`X<const int()>` the type `X<int()>`. `untempN` and the substitution of template
arguments had the same mistake.

2026.12.29: The functions of `dealias` combine the cv-qualifiers of a type with
those of the alias that it names. With `using R = int &;` and
`using Ci = const int;`, `const R` is now `int &`, and `volatile Ci` is
`const volatile int`. Before, the result had an additional `Tqualified` node
around the type of the alias, thus `X<const R>` and `X<int &>` had different
names.

2026.12.29: `cpp2v` prints the initializer of a structured binding declaration
with automatic storage duration as
`Eunsupported "under-aligned structured binding declaration"` in three cases where
a compiler can give the object less alignment than its type. In the first and the
last case, `wp_decl` gave the object the alignment of its type before.

- The declaration has less alignment than its type, or than the elements of an
  array. An example is `__attribute__((aligned(1))) auto [x, y] = e;` for a class
  with an `int` member. An ordinary variable of a class type with such an
  attribute already had the type `Tunsupported "under-aligned variable"`.
- The type of the declaration names a typedef that raises the alignment, as in
  `auto [x, y] = p;` with `typedef S S8 __attribute__((aligned(8))); S8 p;`. GCC
  ignores this typedef for a class. The rules did not support the bindings of such
  an object before.
- The declaration copies an array, and its initializer uses an array type with
  the same type of elements and a lower alignment, or an array that is declared
  with an attribute that lowers its alignment. An example is
  `auto [x, y] = c ? a : b;` with
  `typedef int I1 __attribute__((aligned(1))); I1 a[2]; int b[2];`. GCC gives this
  expression the type of its second operand. `cpp2v` refuses such an initializer
  also where the object has the natural alignment, as in `c ? b : a`.

2026.12.29: `cpp2v` prints the GNU operator `a ?: b` as `Eunsupported` where Clang
and GCC can give it a different type, value category or object. Examples are
`b ?: false` with `bool b` (`int` in Clang, `bool` in GCC), `const int &r = i ?: c`
with `int i = 1` and `const int c` (a temporary in Clang, `i` in GCC), and `*p ?: x`
with a class type, because GCC evaluates `*p` again after the conversion to `bool`.
For operands of class type, Clang can also copy a result that GCC moves, for example
`D() ?: d` with `const D d`. So `a ?: b` is unsupported for two classes if neither is
derived from the other.
The expression is unsupported too if `a` is `volatile` or if an operand is a
bit-field, and so are `sizeof`, `alignof`, `typeid` and `noexcept` of an unsupported
`a ?: b`.

2026.12.28: The logic no longer fixes the bits of a NaN that a floating-point
operation gives. If the result of `+`, `-`, `*` or `/`, of unary `+` or `-`, of a
conversion between floating-point types, or of a compound assignment is a NaN,
the postcondition must hold for each NaN of the type. The new relation
`float_result` (`semantics/values.v`) states this in `wp_operand_binop`,
`wp_operand_unop`, `wp_operand_cast_float` and `wp_lval_bop_assign`. For each
other result it is equality. A specification with the postcondition
`Vfloat ft (float_value.add a b)` needs the precondition that this value is not a
NaN (`float_value.is_nan`), or `float_result` in the postcondition.

`float_value.is_signaling_nan` tells a signalling NaN from a quiet one, and
`float_value.default_nan` is quiet now. `float_value.opp` changes the sign bit of
a NaN too. Before, it returned the NaN without a change.

`cpp2v` does not print a translation unit for i386 with `-malign-double`: there, a
copy can change the bits of a NaN.

2026.12.28: The type checker (`cpp2v -check-types` and `#[check_types]`,
`syntax/typed.v`) checks the condition and the body of `while` and `switch`.
Before, it ignored each error there. The condition of a `switch` must have an
enumeration type, or an integral type that the integral promotions do not
change.

The type checker also accepts more valid programs:
- The GNU operator `p ?: q`. `Eopaque_ref` must have the type and the value
  category of the expression that `Eif2` or `Earrayloop_init` binds.
- Calls and explicit casts that give a prvalue of a type such as `const bool`,
  for example `if (f())` with `const bool f();`, or `static_cast<const E>(1)`
  with an enumeration `E`. The cv-qualifiers are not part of the type of the
  prvalue.
- Declarations where a variable uses an earlier one (`int x = 1, y = x;`), and
  arrays that a string literal initializes (`char s[] = "abc";`).
- Compound assignments, `++` and `--` for `volatile` objects.
- Templates (`check_mtu`): initializations, conditions and operators with a
  dependent operand or a dependent type.
- `return;` in a function that returns `const void`.
- Calls of a function that returns an rvalue reference to a function, and unary
  `+` on a pointer.

The type and the length of an `Earrayloop_init` must be those of its source
array, and its second operand must initialize an element.

In the AST of a template, unary `+` on a pointer to a dependent type has the type
of the pointer. Before, it had the type `long long`.

2026.12.28: The type checker (`cpp2v -check-types` and `#[check_types]`,
`syntax/typed.v`) accepts more valid programs:
- GNU statement expressions. The type of `({ int x = 3; x; })` is the type of
  the value of the last statement, also with labels and attributes, or `void`
  if that statement does not have a value. Before, the checker rejected each
  `Estmt`.
- `const` arrays through a typedef (`typedef int B[2];`). `const B` has two
  forms in the AST, `Tconst (Tarray Tint 2)` and `Tarray (Tconst Tint) 2`, and
  the checker now compares them as the same type. Before, it rejected for
  example `g(B{1, 2})` with `void g(const B &);`.

2026.12.28: `cpp2v` checks the alignment of a temporary that a reference to an
over-aligned type refers to, for example `f(I64(5))` with
`typedef int I64 __attribute__((aligned(64)));` and `void f(const I64 &)`. The
reference gives a proof the alignment 64, but the compilers can give the
temporary only the natural alignment, so false specifications had proofs. A
no-op cast now asks for a proof of the alignment:
`Ecast (Cnoop (Tref (Trealigned 64 Tint))) (Ematerialize_temp e vc)`. BRiCk
gives a temporary only the natural alignment, so such a proof is stuck, also
where a compiler uses the higher alignment.

A scalar temporary is now `Eunsupported`, like the other under-aligned
temporaries, if an explicit cast hides the lower alignment, as in `f((int)g())`
where `g` returns an `int` typedef `I1` with `aligned(1)`, or if it is bound to a
reference to such a typedef, as in `h(5)` with `void h(const I1 &)`. A temporary
array of elements whose alignment a typedef raises is `Eunsupported` too.

2026.12.28: `cpp2v` prints `if !consteval { a } else { b }` as
`Sif_consteval b a`, which is the AST of `if consteval { b } else { a }`.
Before, it ignored the `!` and printed `Sif_consteval a b`. The first statement
of `Sif_consteval` is always the one for an evaluation at compile time.

2026.12.28: The rules of `goto` (`logic/stmt.v`) also cover jumps into a nested
statement (`wp_enter`), past declarations without an initializer, and back in
a `switch` body to a label before the `case` that was entered (`Kcase`). The
goals of other jumps do not change. Changes for proofs that use the
definitions directly:
- `Kblock tu ρ ss Q` replaces `Kblock (wp_block tu ρ) ss Q`. This also changes
  how goals print.
- `jump_to` and `skipped` take the translation unit and the region in place
  of `wp_block`.
- `wp_block_unfold` has `Kpast tu ρ B s ss Q` where it had `Klabels B s Q`.
  It computes to `Klabels B s Q` if no `goto` jumps back to a label nested in
  `s` (`Kpast_no_targets`).
- `wp_block_label_unroll`, `wp_block_label_once` and `wp_block_label_inv`
  have `Kinner` in their premises.
- `Kblock_goto` has the premise that the label is on a statement of the block.
- `is_label` and `head_labels` are in `syntax/goto.v`.
- The support report rejects a function body with a jump that the rules do
  not cover.

The proofs of `model/opsem` cover these rules. The incomplete machine
(`machine.v`) now runs `goto` as the complete machine does; before, it looped.

2026.12.28: `cpp2v` gives the right number to each `Eopaque_ref` when it prints
one expression more than one time, for example the default argument `f() ?: 3` in
`g() + g()`. Before, the second copy referred to the number of the first copy,
which can be the number of an enclosing `Eif2`. The operands of `,`, `&&` and
`||` do not start again with the number 0.

2026.12.28: The rules for the GNU operator `common ?: el` (`Eif2`,
`logic/expr.v`) follow the AST that `cpp2v` prints. They evaluate `common` with
the new definition `wp_cond2_common`, and bind the result to
`localname.opaque n`, which `Eopaque_ref n` reads. A glvalue `common` is the
object itself, without a copy. A prvalue `common` of value type goes into a
temporary, which `FreeTemps` destroys at the type of `common`. Before, the rules
always initialized a temporary and destroyed it at the type of the result. The
rules for glvalues and operands also bound it to `localname.anon n`, so no proof
could read it.
The former `wp_init_condition2` was unsound. Its conclusion initializes an object
at `p`, but its premise started with `Forall p`, which binds a different `p`. The
premise initialized the common operand at this new `p`, and then the result at the
same `p`, not at the address of the object. If the common operand was a call that
returns `D &`, a proof owned both the returned reference and the fields of the
result at `p`, which is a contradiction. The rule now has the arguments `ity` (the type of the
object, as in `wp_init_condition`) and `addr`.
The new rule `wp_operand_opaque_ref` gives the value of an `Eopaque_ref` that is
a prvalue: it is the lvalue-to-rvalue conversion of the temporary.

2026.12.26: `cpp2v` names the closure field that holds a capture of `this` or
of `*this` `field_name.CaptureThis` (`Nid ".this"`), the name that
`Ecapture_this` reads. Before, the field had the name `Nid "this"`, and no
rule could read the capture. For a by-copy capture `[*this]`, the field holds a
copy of the object, and `cpp2v` prints `this` in the body of the lambda as the
address of the field, `Eaddrof (Ecapture q field_name.CaptureThis cls ty)`.
Before, it printed `Ecapture_this`, which reads a pointer from the field.

2026.12.26: `cpp2v` prints exceptions. `throw e` is `Ethrow ty elide init`,
`throw;` is `Erethrow`, and `try B catch ... H` is `Stry fn_try B handlers`,
with a `Hcatch x ty init body` or a `Hcatch_all body` for each handler
(`syntax/core.v`, `syntax/preliminary.v`). Before, `throw` was
`Eunsupported "CXXThrowExpr"`, and a `try` block was printed as its try-block,
without the handlers. `Ethrow` and `Erethrow` have no rule. The new rule
`wp_try` (`logic/stmt.v`) gives `Stry` the meaning of its try-block, as
before; `syntax/supported.v` reports such a statement as partial. Four more
facts about exceptions are printed, and no rule uses them: `Enew` has a new
last argument `cleanup`, the deallocation function that Clang selected for an
exception in the initialization (`new_cleanup.t`); and `abi.t` has the new
fields `exceptions` (Clang's language option `CXXExceptions`), `unwind` (the
functions run the cleanup and the handlers of an exception) and
`exn_alignment` (the alignment of the storage of an exception object).
`-fno-exceptions` makes `exceptions` and `unwind` `false`. A new-expression
that passes the alignment to a parameter that is not a `std::align_val_t`, for
example a reference, is now `Eunsupported`: Clang passes the alignment as a
value there. Terms and patterns
with `Enew` or `abi.mkT` need the new arguments, and code that matches on all
constructors of `Expr` or `Stmt` needs the new cases. Translation units
compiled with and without `-fno-exceptions` now have different ABI records.

2026.12.26: cpp2v prints the initializer of a structured binding declaration in
a block with static or thread storage duration (`static auto [x, y] = e;`,
`thread_local auto [x, y] = e;`) as `Eunsupported`. Before, it printed the
same `Ddecompose` as for `auto [x, y] = e;`, and `wp_decl` made a new object
at each execution of the declaration, where C++ has one hidden variable
and initializes it once. A proof that runs such a declaration now stops there.
A use of a binding of such a declaration is `Eunsupported` too. Before, it was
`Evar "x"`, which could be a parameter `x` of another function (from a default
member initializer of a local class). At namespace scope, the initializer is
`Eunsupported` only for `thread_local`, and a use of a binding is
`Eunsupported` where it was an `Eglobal` with the name of no global variable or
of a `thread_local` one; the bindings of a tuple-like type with static storage
duration are global variables and do not change.
Structured bindings with automatic storage duration do not change.

2026.12.26: `cpp2v` prints the body of the static invoker (`__invoke`) of a
lambda without captures as a call of the function call operator on a closure
object without captures
(<https://eel.is/c++draft/expr.prim.lambda.closure#11>). The conversion of the
lambda to a function pointer returns a pointer to this function, if the call
operator is not `static`. Before, the body was empty (`Sseq nil`), as in Clang's
AST. So in the logic a call through the function pointer did nothing, or ended
without a `return` if the lambda has a result. The body is `Sunsupported` if `cpp2v` cannot
pass on a parameter or the result (for example, an object of class type), and
for a variadic invoker. A proof that used the empty body is not valid and must
change.

2026.12.26: `cpp2v` prints the value-initialization `T()` as the
zero-initialization of the object, and not as a call of `T::T()`, if `T` is an
aggregate that is not empty and its default constructor is trivial. This
includes `new T[n]()` and the initializer `T()` of a base class. For
`struct Z { int x; };`, `Z()` is now `Einitlist [Eimplicit_init "int"] None "Z"`,
the same as for `Z z{};`. The rules now give the members the value zero. A proof that
used the specification of the trivial constructor at such an expression uses the
rules for initializer lists instead. The other forms still call the constructor
(see `zeroInitPrintable` in `PrintExpr.cpp`).

2026.12.16: `wp_union_copy` (`logic/func.v`), the meaning of a union's
defaulted copy/move operations, gives the bytes of the copied member the
ownership `(mut_type m q).1`, as `union_defR` does: `cQp.c q` for a `const`
member, and `q` for any other member. This holds for the source (in a union
owned with `q`) and for the destination (`q := 1$m`). Before, the destination
got `rawsR 1$m` also for a `const` member, and a write to that member
verified; such a write is undefined behavior. Proofs that copy a union with a
`const` member now give the source's bytes with `cQp.c q` and get the
destination's bytes with `1$c`. Members that are not `const` are not affected.
cpp2v gives no body to the defaulted copy/move constructors of a union with a
member that is not `const` but has a `const` subobject (an array of `const`
elements, or a class with `const` members): one `rawsR` cannot give different
ownership to different bytes.

2026.12.16: `cpp2v` no longer prunes the function definitions that each object
file has, like it already does for variables. For example, a function that is not
inline is kept when its file is included, also if the main file does not use it.

2026.12.16: `cpp2v` no longer misses the declaration of a function or variable
without a definition if its first declaration is in the body of a pruned
function (for example `std::terminate`), or is a specialization that Clang
creates (for example `std::getline`, also with `--no-pruning`).

2026.12.15: `cpp2v` prunes the declarations that are not reachable from the main
file, which makes the generated files much smaller. The roots are the
declarations of the main file, and, in the whole translation unit, the explicit
template instantiation definitions (not `extern template`) and the variables
that each object file has (for example the ones with a dynamic initialization).
If the main file only has preprocessor directives then nothing is pruned. As a
consequence, if the source of `b` includes the source of `a`, then
`sub_module a b` only holds when `b` uses everything in `a`. The former output is
available with `--no-pruning`. Inline `cpp.prog` programs are pruned as well.

2026.12.13: cpp2v adds the version attribute (`target`, `target_version`,
`target_clones`, `cpu_specific`, `cpu_dispatch`) to the link name of a
multiversioned function. The versions have one mangled name, so the parser
merged the declaration of one version with the definition of another. Now the
name has two link names and the parser drops it.
`link_check` reports a multiversioned function without a mangled name (for
example `extern "C"`) as `Lunsupported_link_name`.

2026.12.13: cpp2v prints `Dtype_link n key` for each record and enum type
`n`: `key` is its Itanium mangled name. A type name with two different keys in
one unit denotes two types (for example `Tag<int**>` and
`Tag<int* __restrict*>`), so the parser makes the type `Gunsupported`, also
when the two definitions are equal.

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

2026.12.03: `semantics/link_check.v` defines the link-time checks
`link_check : list translation_unit -> list link_error` for the units of a
whole program. They report declarations without a definition (and undefined
weak symbols), entries and exception specifications that do not agree between
units, different ABIs, `alias`/`ifunc` targets, a C++ name with two link names,
two C++ names with one link name (asm labels, `extern "C"` names; in one unit,
also names with internal linkage), names with internal linkage in more than one
unit, unsupported symbols that another unit also has, asm labels or unmangled
names that start with `_Z` (the compiler gives such names to entities that the
units do not record, such as base-object constructors and vtables), and asm
labels on constructors and destructors or with special characters. If
they report nothing except missing definitions (`link_compatible`),
`denoteModule_link_check` (`logic/link_check.v`) gives a declaration in one unit
the facts of the unit that defines it.

2026.12.03: `translation_unit` has a new first field
`symbol_links : list (obj_name * link_info)`, so code that calls
`makeTranslationUnit` needs one more argument (`[]`) before the others. cpp2v prints
`Dlink n sym mangled internal weak target` for each variable and function `n`
that it prints or reports as unsupported: its link name (the asm label, else the
mangled name), whether that is the mangled name, whether it has internal
linkage, whether it is weak, and its `alias`, `weakref` or `ifunc` target. cpp2v
used to drop asm labels and these attributes. A name with two different link
names in one unit denotes two entities, so the parser drops it
(`dropped_symbols`). The type check (`check_tu`) accepts a reference to a dropped
symbol at its annotated type.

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

2026.12.01: `VStruct` has two new last fields. `vs_nonpublic_vbases` lists
the virtual bases that are not public bases of the class (no path to them has
only public steps). `vs_mixed_access_vbases` lists the virtual bases that a
public path and a non-public path both reach. Code that builds a `VStruct`
needs the new fields. `dyncast_in` and
`dyncast` now give a `dyncast_result`, not an `offset`: `DcOffset off` is the
result at the static offset `off` from the operand, as before, and
`DcPhase phase src tgt` is a result that is located through a virtual base.
The three `dynamic_cast` rules continue with `dyncast_at`, which asks the client
for the `vbase_ptr` facts and the `[phase]` path in the `DcPhase` case.
A cast whose result depends on the access of a virtual base in
`vs_mixed_access_vbases` is undetermined (`None`).
`public_path` and `base_paths` also accept classes with virtual bases.

2026.11.25: cpp2v keeps `[[clang::trivial_abi]]` classes with bit-fields
`Dunsupported`, instead of exposing them as opaque records. Their argument
lifetime is unsupported even when their field layout is hidden.

2026.11.24: `Cast` has a new constructor `Cderived2vbase (END : type)`, a
derived-to-base conversion to a virtual base class (see `syntax/core.v`). cpp2v
prints it for conversions to a virtual base, which were `Cunsupported`; a
conversion to a base of a virtual base is a `Cderived2base` of a
`Cderived2vbase`, and conversions to non-virtual bases of a class with virtual
bases are now `Cderived2base`/`Cbase2derived`. Exhaustive matches
on `Cast` need a new case. The rules for `Cderived2vbase` read the vtable
pointer, owned through the new `vptrR cls q`: a constructor of a class with
virtual bases gets `this |-> vptrR cls 1` after initializing its non-virtual
bases, and its destructor gives it back, so such specifications return it in
their postcondition (destructors: take it in their precondition), as part of
the `Rep` of the non-virtual part.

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

2026.11.17: Classes with virtual base classes are no longer `Gunsupported`.
- `GlobDecl` has a new constructor `Gvstruct (_ : VStruct)`; cpp2v emits
  `Dvstruct` for a complete, non-dependent class with a (direct or indirect)
  virtual base. Exhaustive matches on `GlobDecl` need a new case.
- `wp_init_constructor` and `wp_init_inherited_constructor` now match on
  `glob_def σ cls`: the existing premise applies to `Gstruct`, `Gunion` and
  `Gopaque`, a `Gvstruct` goes through `wp_init_complete_vstruct`, and
  anything else is an `ERROR`. Previously, constructing an object of a class without a size
  (e.g. `Gunsupported`) was vacuously provable. Clients of these axioms must
  show which kind of class they construct: `wp_init_constructor_plain` and
  `wp_init_inherited_constructor_plain` take the old premise for a class that
  `is_plain_class` in the translation unit.
- New: `vbase_ptr`, `vbaseR`, `nv_tblockR`, and the `Gvstruct` cases of
  `wp_ctor`, `wp_dtor`, and `wp_destroy_named`.
- `nv_tblockR`, the storage of the non-virtual part, is abstract like
  `tblockR` at class types, so the logic does not need the size of the
  non-virtual part; `VStruct` records only its alignment.
- Complete objects of such classes are constructed and destroyed only when
  `vstruct_layout_ok` accepts their layout: the data of the virtual bases
  and of the non-virtual part must be pairwise disjoint, but each may
  overlap the tail padding of another (e.g. empty virtual bases, or a
  virtual base in the tail padding of a base class).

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


