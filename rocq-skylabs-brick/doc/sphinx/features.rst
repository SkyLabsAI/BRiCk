.. _features:

#################
Language Support
#################

The |project| program logic is aimed to be a formalization of pragmatic C++. Its feature set is guided by the requirements of low-level program verification and also some pragmatic considerations.

Status
======

This page describes |project| and ``cpp2v`` as of October 2026. Each entry links to its tracking issue where one exists. The
:file:`CHANGES.md` file at the repository root lists breaking changes.

A C++ construct that |project| does not fully support falls into one of the
following categories, from most to least disruptive:

Rejected by ``cpp2v``
  ``cpp2v`` stops with a fatal error. No part of the translation unit can be
  verified.

Unsupported declaration
  ``cpp2v`` emits ``Dunsupported`` for a type and continues. Functions whose
  code needs that type cannot be verified; other functions in the
  translation unit are unaffected.

Opaque record
  ``cpp2v`` emits ``Dopaque`` for a record whose body it cannot model, keeping
  its size, alignment, destructor, and :cpp:`operator delete`. Code that only
  passes, stores, or destroys objects of the type can be verified against
  specifications of its member functions; code that needs the record's
  members or bases cannot.

Unsupported syntax
  ``cpp2v`` emits ``Eunsupported``, ``Sunsupported``, ``Tunsupported``, or
  ``Bunsupported``. These have no semantics: a proof that reaches one gets
  stuck.

No semantics
  ``cpp2v`` translates the construct faithfully, but the program logic has no
  rule for it. A proof that reaches it gets stuck.

Partial
  The program logic covers the construct, but not all of its behaviors, or
  covers it with a documented restriction.

``skylabs.lang.cpp.syntax.supported`` checks a translation unit for many of
these constructs.

Unsupported Features
====================

.. list-table::
   :header-rows: 1
   :widths: 40 20 40

   * - Feature
     - Category
     - Notes
   * - Coroutines, computed :cpp:`goto` (``goto *p``), MSVC inline
       assembly, SEH (``__try``)
     - Rejected by ``cpp2v``
     - Any statement kind that ``cpp2v`` has no printer for is fatal.
   * - Bitfields
     - Opaque record
     - A record with a bit-field becomes an *opaque boundary* (``Gopaque``):
       ``cpp2v`` keeps its size, alignment, destructor, and
       :cpp:`operator delete`, but not its members or bases. Callers can own
       such an object through an abstract ``Rep``, pass it by value, and
       destroy it. Accessing its members, verifying its member functions,
       ``anyR``, changing its :cpp:`const`-ness, and :cpp:`delete` are not
       supported. Records that also have a virtual base, and C records, remain
       unsupported declarations.
       `BRiCk#307 <https://github.com/SkyLabsAI/BRiCk/issues/307>`_
   * - :cpp:`virtual` inheritance (virtual base classes)
     - Unsupported declaration
     - This includes standard types built on it, e.g. :cpp:`std::basic_ostream`.
   * - Under-aligned fields or base classes (e.g. some :cpp:`[[gnu::packed]]`
       records)
     - Unsupported declaration
     - Typed pointers in |project| imply natural alignment. Packed records
       whose fields are all bytes, or whose fields are explicitly aligned,
       are supported.
   * - Template parameter packs, unresolved concept specializations
     - Unsupported syntax
     - Pack *arguments* and :cpp:`sizeof...` are supported.
   * - Variable-length arrays
     - Unsupported syntax
     - Their initialization has no semantics. The array bounds of typedefs,
       variables and function parameters of variably modified types are
       evaluated where the type is declared and must be greater than zero
       (``Dvla_bounds``). Condition variables of, and casts to, such types
       are unsupported.
       `BRiCk#59 <https://github.com/SkyLabsAI/BRiCk/issues/59>`_
   * - Exceptions: :cpp:`throw`, :cpp:`try`, dynamic exception
       specifications
     - Unsupported syntax
     - |project| additionally *assumes* that function calls do not throw.
       `BRiCk#15 <https://github.com/SkyLabsAI/BRiCk/issues/15>`_
   * - Lifetime-extended temporaries, e.g. :cpp:`const T& x = f();` or
       :cpp:`std::initializer_list<int> il = {1, 2, 3};`
     - Unsupported syntax
     - These require scope-extruded temporaries.
       `BRiCk#272 <https://github.com/SkyLabsAI/BRiCk/issues/272>`_
   * - :cpp:`long double` (x87 extended precision), vector types
       (``__vector_size__``), block pointers
     - Unsupported syntax
     -
   * - Unknown cast kinds, non-default calling conventions
     - Unsupported syntax
     -
   * - :cpp:`goto` backward, into a nested statement, or past a
       declaration (even a vacuously initialized one)
     - No semantics
     - Forward :cpp:`goto` to a later statement of the same or an enclosing
       block is supported (``Kblock`` in ``logic/stmt.v``); other jumps reach
       the function boundary as ``Goto l``, which is ``False``.
       `BRiCk#515 <https://github.com/SkyLabsAI/BRiCk/issues/515>`_
   * - :cpp:`if consteval`
     - No semantics
     -
   * - GCC inline assembly (:cpp:`asm`)
     - No semantics
     - See :ref:`machine-interop` for the supported interface to assembly.
   * - Defining variadic functions (:cpp:`va_arg`)
     - No semantics
     - *Calling* variadic functions, e.g. :cpp:`printf`, is supported.
   * - GNU statement expressions (``({ ... })``)
     - No semantics
     -
   * - :cpp:`offsetof`
     - No semantics
     - Single-field :cpp:`offsetof` is translated but has no rule; other forms
       (nested members, array elements, bases) are unsupported syntax.
   * - :cpp:`reinterpret_cast`
     - No semantics
     - `BRiCk#156 <https://github.com/SkyLabsAI/BRiCk/issues/156>`_
   * - Member pointer operators (:cpp:`.*`, :cpp:`->*`) and calls through
       member function pointers
     - No semantics
     - Member pointer *types* have a layout, and null member pointers can be
       created. Default-initializing a member pointer is an error.
   * - Explicitly defaulted constructors and methods that ``cpp2v`` does not
       elaborate
     - No semantics
     - Implicit and defaulted members that Clang elaborates are supported.
   * - Initializing members of anonymous structs or unions in a constructor
       initializer list; indirect or self initialization of unions
     - No semantics
     -
   * - Destroying :cpp:`operator delete`
     - No semantics
     -
   * - Default arguments of reference type
     - No semantics
     - `BRiCk#390 <https://github.com/SkyLabsAI/BRiCk/issues/390>`_
   * - :cpp:`dynamic_cast`, :cpp:`typeid`
     - Partial
     - ``supported`` accepts both, but their rules are stuck (sound but
       incomplete) on:

       * a failing :cpp:`dynamic_cast` to a reference, which throws
         :cpp:`std::bad_cast`, and :cpp:`typeid` of a null glvalue (such as
         :cpp:`typeid(*p)` for a null :cpp:`p`), which throws
         :cpp:`std::bad_typeid` (see exceptions);
       * operands whose class has no virtual member functions of its own
         (including implicitly virtual overriders and destructors): casts
         and :cpp:`typeid` of a polymorphic object read its dynamic type
         from ``derivationR``, which only such classes carry;
       * :cpp:`typeid` of a type outside ``typeid_ok``
         (``logic/typeid.v``), for instance function and member pointer
         types, and classes in anonymous namespaces or local to functions.

       :cpp:`std::type_info::operator==` has an assumed specification
       (``specs/type_info.v``) for clients to link.
       `BRiCk#511 <https://github.com/SkyLabsAI/BRiCk/issues/511>`_,
       `BRiCk#512 <https://github.com/SkyLabsAI/BRiCk/issues/512>`_
   * - Function-local :cpp:`static` variables
     - Partial
     - ``wp_program`` (``logic/program.v``) gives the initial
       ``static_initialized`` ownership of each static local of the program.
       The specification of a function that uses one takes the token as a
       precondition. :cpp:`thread_local` static locals are not supported.
   * - Changing the active member of a :cpp:`union`
     - Partial
     - The ``union_change`` rule is disabled pending a sound formulation as
       part of assignment. Implicit union copies translate to an empty body.
       `BRiCk#345 <https://github.com/SkyLabsAI/BRiCk/issues/345>`_
   * - Implicit copy assignment of byte arrays
     - Partial
     - Gets stuck at :cpp:`__builtin_memcpy`. `BRiCk#369 <https://github.com/SkyLabsAI/BRiCk/issues/369>`_
   * - Zero-initialization
     - Partial
     - Only trivial cases are supported. `BRiCk#135 <https://github.com/SkyLabsAI/BRiCk/issues/135>`_
   * - :cpp:`volatile`
     - Partial
     - :cpp:`volatile` qualifiers are ignored. Default-initialization of a
       :cpp:`volatile` object is unsupported.
   * - :cpp:`switch`
     - Partial
     - Mixing :cpp:`switch` with other control flow (e.g. Duff's device) is
       not supported.
   * - Atomics
     - Partial
     - All atomic accesses must be sequentially consistent [#weak-mem]_.
       Compare-exchange is supported on integers, not pointers.
   * - :cpp:`template` code
     - Partial
     - Templates can only be reasoned about *after* instantiation to specific
       arguments.
   * - Translation unit initialization (initialization of globals)
     - Partial
     - ``wp_program`` (``logic/program.v``) runs the initializers of the
       program in each order that keeps the definition order of the
       variables with ordered initialization in each translation unit, then
       calls the entry point without arguments. Inline variables and
       template specializations have an unspecified order. It does not do
       static initialization first, and does not model the destructors of
       static objects. Programs with :cpp:`thread_local` variables are not
       supported.
   * - Flexible array members, `transparent replacement
       <https://eel.is/c++draft/basic.life#8>`_
     - Not supported
     - Flexible array members are not standard C++ but are common in
       practice.

Floating point arithmetic and comparisons are supported for IEEE-754 formats
(half, single, double, and quad precision), with semantics given by Flocq.
x87 :cpp:`long double` values are abstract.

Soundness Caveats
=================

The following are known ways in which a proof can be weaker than it appears.

* **Exceptions.** Function calls are assumed not to throw.
* **Member functions** are modeled as functions. Exploiting this requires
  :cpp:`reinterpret_cast`.
* **Defaulted functions.** |project| relies on the semantics of defaulted
  functions (default constructors, assignment operators, etc.) as generated by
  Clang. A different compiler may generate different, still correct, code
  that invalidates your proof.
* **Names with internal linkage** do not include their translation unit. If
  two units each define :cpp:`static int n;`, the linked program has one
  ``n``, so ``wp_program`` initializes and owns one object where the real
  program has two. The same applies to the static locals of identical
  :cpp:`static` functions in two units, and to their ``static_initialized``
  tokens. ``wp_program_units`` (``logic/program_link.v``) avoids this:
  its premise ``program_units tus σ`` requires that ``link_check tus``
  reports no error, and ``link_check`` rejects a name with internal linkage
  in two units. The closed-world part of this premise (the units ``tus``
  are the whole program) is trusted.
* **Order of initialization.** cpp2v prints the variables of a translation
  unit with ordered initialization in definition order (``Dinit_order``), and
  ``wp_program`` trusts that the program initializes them in this order. The
  cram test ``init_order.t`` compares this order with the order of a program
  that Clang compiles.

Other known soundness bugs, and the pull requests that fix them, carry the
`soundness label <https://github.com/SkyLabsAI/BRiCk/issues?q=is%3Aopen+label%3Asoundness>`_.

Trusted Base
------------

The program logic is stated axiomatically: ``rocq-skylabs-brick/theories``
contains about 450 ``Axiom`` declarations. The models under
``theories/lang/cpp/model`` currently contain 8 ``Admitted`` lemmas
(``simple_pred.v``, ``inductive_pointers.v``, ``inductive_pointers2.v``).

Deviations from the Standard
============================

In certain instances, |project|'s semantics deviates from the C++ standard.

* |project|'s semantics do not currently permit "pointer zapping". See :ref:`no-pointer-zapping`.
* |project| uses `Tnum sz sgn` to represent all integer types rather than the standard types :cpp:`char`, :cpp:`short`, :cpp:`int`, :cpp:`long`, :cpp:`long long`.
* |project| is based on the Clang front-end IR. We believe that this is a reasonable proxy for source-level C++.
* The |project| program logic *assumes* that the abstract syntax tree is well-typed and uses this assumption to avoid performing type checking within the semantics. If you are using `cpp2v` to generate the AST, then Clang will ensure that the syntax tree is well typed.

Toolchain Requirements
======================

* ``cpp2v`` requires LLVM 20 through 22 (as tested in CI). The release images
  use LLVM 22.
* Generate the AST with exactly the same Clang flags and target as your build.
  The AST fixes implementation-defined behavior, such as the sizes of integer
  types (whether incrementing a :cpp:`long` holding ``0x7fffffff`` overflows),
  and the code Clang generates for defaulted functions.

Extensions to the Standard
===========================

|project| also extends the C++ standard in limited ways to make low-level program verification possible.
For example, inter-operation with assembly (see :ref:`machine-interop`), sharing data across address spaces, etc.
We believe that our extensions are conservative and characterize the way that low-level programmers rely on compilers to work.

.. [#weak-mem] We plan to support weak memory C++ in the future based on other work in Iris.
