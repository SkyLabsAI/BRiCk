# Temporaries for classes passed and returned in registers (bk42)

Claude (Anthropic) wrote this note. The code is in `logic/initializers.v` (`temp_copy`,
`pass_copy`, `pass_copies`, `temp_ctor_arg`), `logic/stmt.v` (`wp_return`, `wp_return_nrvo`),
`logic/func.v` (`Kreturn`), `logic/call.v` (`wp_args`), `syntax/translation_unit.v`
(`temp_copy_ctor`) and cpp2v's `PrintDecl.cpp` (`passByTemporary`). The automation is in auto's `hints/nrvo.v`, `wp_invoke.v` and
`hints/arguments.v`.

## Problem

[class.temporary]/3 (current draft): "When an object of type X is passed to or returned from a
potentially evaluated function call, if X is
- a scalar type or
- a class type that has at least one eligible copy or move constructor ([special]), where each
  such constructor is trivial, and the destructor of X is either trivial or deleted,

implementations are permitted to create temporary objects to hold the function parameter or result
object, as follows:
- The first such temporary object is constructed from the function argument or return value,
  respectively.
- Each successive temporary object is initialized from the previous one as if by
  direct-initialization if X is a scalar type, otherwise by using an eligible trivial constructor.
- The function parameter or return object is initialized from the final temporary as if by
  direct-initialization if X is a scalar type, otherwise by using an eligible trivial constructor."

The note says why: "This latitude is granted to allow objects to be passed to or returned from
functions in registers." For a scalar the copy is not observable. For a class it is: a constructor
that stores `this` stores the address of the first object, and the program can compare it with the
address of the last one.

BRiCk identified the objects:
- Returns: the callee's return object was the caller's object (`init_receive`:
  `[| addr = res |] -* Q`). Gate pass bk42 (auto `tests/unsound` row 79) proved `\post False` for
  a program that returns `struct P { P *self; P() : self(this) {} }`. Clang returns it in RAX.
- Parameters: `wp_arg` initialized the parameter object directly from the argument. Row 90
  (`byvalue_param_temp`) proved `\post False` for a program that passes the same class by value.

## Which classes: the cpp2v field

`Struct`, `Union` and `Opaque` have the field `s_pass_by_temporary : option obj_name` (`u_`,
`o_`). cpp2v sets it to `Some ctor` if the class satisfies [class.temporary]/3: at least one eligible
copy or move constructor, each of them trivial, and a trivial or deleted destructor. A constructor
that is deleted, or whose constraints do not hold, is not eligible. Clang uses the same rule to pass
a class in registers (`canPassInRegisters`, with the Itanium C++ ABI), except for `trivial_abi` (see
below). `ctor` is the eligible constructor that makes the copy: the move constructor if there
is one, else the copy constructor, as NRVO's move. When two constructors differ only by their
constraints, cpp2v uses the key of the eligible declaration. `ctor` is trivial, so the TU has it with a
`Defaulted` body also without elaboration (`Oimplicit_*_ctor` in `parser.v`). This includes a trivial
implicit copy constructor that is deprecated because the class declares a copy assignment operator.
C structs and unions get `None`: C has no constructors.

There are three exceptions. For the classes in this list that have no constructor with a body, a proof
cannot pass or return the class by value. This is incomplete, but sound:
- cpp2v does not print the body of the copy or move constructor of some unions: a union with a member
  that has a const subobject, or with a `[[no_unique_address]]` member.
- cpp2v refuses a constructor with a reference to an under-aligned type as its parameter, such as
  `S(const S1 &) = default;` with `typedef S S1 __attribute__((aligned(1)));` (SkyLabsAI/BRiCk#774). The TU
  does not have the constructor.
- GCC copies more classes than [class.temporary]/3 allows (SkyLabsAI/BRiCk#822), see below.

If the parameter is a reference to an over-aligned type, the TU has the constructor, but the copy is
unsound: see [pr-619.md](pr-619.md).

### Classes that only GCC copies

GCC decides with its own flags. It does not see that an implicit copy or move constructor is deleted
or not trivial because of a base or a member, or that the constraints of a constructor do not hold.
Clang and the standard construct the object in place. We compared 71 classes, and 71 classes that
have one of them as a member, on x86-64 with GCC 12.5, 13.5, 14.4, 15.2 and Clang 22.1.8 (`-O0` and
`-O2`). Examples of classes that only GCC copies:

| Class | Constructor in the field |
|---|---|
| A base or member has a deleted copy constructor, for example a `std::atomic<int>` member | deleted |
| A base has only a defaulted move assignment | deleted |
| A member has a private defaulted copy constructor, or is a `volatile` object of class type | deleted |
| The class, or a base or member, has only constructors whose constraints do not hold | not eligible, or deleted |
| A member has a trivial copy constructor and a template `T(U&&)` that the move selects | the trivial copy constructor |
| The same, with a `volatile` member: all implicit constructors call the template | none; the class is `Gunsupported` |

cpp2v (`gccPassByTemporary`) sets the field for each class that GCC can copy. GCC is sure to construct
the object in place if one of these conditions holds, and only then cpp2v ignores GCC:
- the destructor is not trivial and not deleted;
- the class or a subobject has a virtual function, a virtual base, or an eligible constructor for copy
  or move that the program declares and that is not trivial;
- the class declares its copy and move constructors, and all of them are deleted;
- the implicit copy constructor is deleted because the class declares a move constructor or a move
  assignment operator, and all the declared move constructors are deleted.

If there is no eligible trivial constructor, the field can name a deleted or ineligible constructor.
Without a body the proof cannot make the copy. An ineligible constructor can have a body, for
example when a more constrained overload is deleted and the less constrained one is defaulted.
In the tests with GCC 12 through 15, GCC copies the bytes in this case only when the constructor
is trivial. Its body then gives the members the same values as the byte copy. When a member
constructor template would change a value, GCC constructs the object in place.

`temp_copy_ctor tu ty` reads the field: `NoTempCopy` (also for every type that is not a class),
`TempCopy ctor`, or `TempCopyUnknown` if the class is not defined in `tu`. `TempCopyUnknown` keeps
the rule monotone under `sub_module` (`temp_copy_ctor_mono`): a larger TU can only replace it with
the actual value.

## Rule

```coq
Definition temp_copy tu (ty : type) (x : ptr) (Q : ptr -> mpred) : mpred :=
  match temp_copy_ctor tu ty with
  | NoTempCopy => Q x
  | TempCopyUnknown => ERROR "temp_copy: the class is not defined"
  | TempCopy ctor =>
      Q x                                 (* no copy *)
      //\\
      match drop_qualifiers ty with       (* copy: x is a temporary *)
      | Tnamed cls =>
          Forall y : ptr,                 (* the new object, chosen by the implementation *)
            let ρ := Rbind copy_temp x (Remp None None Tvoid) in
            wp_initialize tu ρ ty y (Econstructor ctor [temp_ctor_arg cls ctor] ty)
              (fun free => interp tu free (destroy_val tu ty x (Q y)))
      | _ => ERROR "temp_copy: not a class"
      end
  end.

Definition pass_copy tu ty x Q :=
  match drop_qualifiers ty with Tnamed _ => temp_copy tu ty x Q | _ => Q x end.
```

- A chain of temporaries is one copy here: the new object `y` is quantified universally. The chain
  differs from one copy only if the program writes to the first object between two copies; see
  "Copies before another argument" below.
- The copy runs the program's own constructor through `wp_init_constructor`, as `wp_return_nrvo`
  does for NRVO, so the constructor's specification applies. The source is `x`, named `copy_temp`
  in a fresh region (NRVO uses the local `x`).
- `temp_ctor_arg` gives the argument from the constructor's parameter type: `static_cast<T&&>(x)`
  for a move constructor, `static_cast<const T&&>(x)` for a copy constructor from `const T&`, `x`
  for one from `T&`. The first two are the arguments of NRVO's move, so an `NrvoMove` instance of
  the class applies here too.
- `x` is destroyed right after the copy. By [class.temporary]/4 a temporary lives to the end of
  its full-expression, so this gives up `x` earlier than an implementation must. This is sound, but
  a program that uses `x` after the copy cannot be verified.
- `ty` keeps its qualifiers for `wp_initialize` and `destroy_val`, so a `const` object is made
  `const`, and the temporary is made mutable before its destruction.
- Ownership: `wp_init_constructor` gives one `tblockR` at `y`; `destroy_val` of `x` gives back the
  storage of the temporary. Net, one object, as before.
- `pass_copy` is equal to `temp_copy` (`pass_copy_temp_copy`), but `simpl` removes it for a type
  that is not a class, so a scalar needs no hint step and no reduction of `tu`.
- `temp_copy` is stronger than the case without a copy (`temp_copy_elim`): the copy is a choice of
  the implementation.

## Where the copies happen

The standard does not put the copy in the caller or in the callee. We put a copy at each position
where GCC or Clang moves the object through registers.

- **Returns, at two positions.** At each position the copy can occur or not, so a proof covers an
  implementation that copies at the first position, at the second, at the two, or not at all.
  - *At the `return` statement* (`wp_return`, `wp_return_nrvo`): after the initialization of the
    result object, and before the destruction of the temporaries of the operand and of the local
    variables. GCC copies here. cpp2v prints an operand with temporaries as `Eandclean e`, which
    destroys them inside `wp_initialize`; the rules drop this `Eandclean` and destroy the temporaries
    after the copy, as `wpi_bases` does for a base class initializer.
  - *At the callee's exit* (`Kreturn`, which runs after `Kcleanup`): after these destructions. Clang
    copies here: it constructs the return value in a stack slot of the callee, and loads it into the
    return register at the end.

  The caller's `init_receive` stays `addr = res`: the caller's object is the last copy.
- **Parameters, at the call.** `wp_args` (`logic/call.v`) evaluates all arguments, then applies
  `pass_copies`, one `pass_copy` for each parameter. The function gets the new objects, and
  `early_destroy` destroys them. GCC 15.2 and Clang 22.1 copy at this position: a later argument that
  writes to the first object through a pointer changes the value of the parameter (tested on x86-64
  with `-O0`, `-O1` and `-O2`, for free functions, function pointers, members, constructors, templates
  and lambdas). `wp_args` serves every call form: function calls, member calls, operator calls, `new`
  (placement arguments) and constructor calls.
- **Variadic arguments are not copied.** The callee reads a variadic argument only with
  `va_arg`, which gives a new object, so the address of the argument object is not observable.
- **Inherited constructors** pass the parameters of the inheriting constructor
  (`Einherited_constructor`) without `wp_args`, so without a copy. This is sound: no new argument
  object is made.

The two positions of a return give different results only if a destructor that runs between them
writes to the returned object through a pointer. A test on x86-64 has a class whose constructor
stores `this`, and a destructor that writes 42 through the stored pointer to an object that holds 1.
The caller gets these values, with `-O0`, `-O1` and `-O2`:

| Destructor that writes | GCC 15.2 | Clang 22.1 |
|---|---|---|
| of a temporary of the operand: `return S(1, W(42));` | 1 | 42 |
| of a local variable: `W w(42); return S(1);` | 1 | 42 |
| of a local variable, with NRVO: `S s(1); W w(42); return s;` | 1 | 42 |

In `wp_return_nrvo`, the case where the copy or move from the local variable `x` is elided has the
copy at the `return` statement too: `pass_copy` destroys `x`, and `Kfree` skips its destruction. If
the operand calls the eligible trivial constructor, the case where that constructor runs has the
same result; the rule does not assume this about the operand.

This changes three trusted definitions, `Kreturn_inner` (and so `wp_func'` and `wp_method'`) and
`wp_args`, and two axioms, `wp_return` and `wp_return_nrvo`, which get a stronger premise. There is
no new axiom and no new heap-logic predicate. Constructors and destructors return `void`, so their
returns do not change.

### Copies before another argument

[expr.call]/8 says that "the initialization of a parameter or, if the implementation introduces any
temporary objects to hold the values of function parameters ([class.temporary]), the initialization of
those temporaries, [...] is indeterminately sequenced with respect to that of any other parameter".
Thus an implementation that makes two or more temporaries for one parameter can copy the first one to
the second one before it evaluates another argument. The rule does not include this execution. It
gives a different result only if the other argument writes to the first object:

```cpp
struct S; S *g;
struct S { int n = 1; S() { g = this; } };
int touch() { if (!g) return 0; g->n = 2; return 1; }
bool f(S s, int k) { return k && s.n == 1; }
bool test() { g = nullptr; return f(S{}, touch()); }
```

The standard permits `true` (two temporaries, `touch()` between them). The rule proves `false`, which
is the result of GCC and Clang in all the tests above. So the rule is **unsound with respect to the
standard** here, and agrees with the two compilers. A second `pass_copy` in `wp_arg`, after the
initialization of the argument, would include this execution; each class argument would then need two
copy steps in a proof.

## Cost and automation (auto)

- Returns: one split at the `return` statement and one at the function's exit, thus four goals, or
  eight for `return x;` with NRVO. The continuation is the end of the function. The split is on by
  default, as for NRVO (`temp_copy_split_B`; `temp_copy_direct_B'` for a class without a copy). A
  scalar has no split.
- Parameters: a split at a call has the rest of the caller as its continuation, so `n` such calls
  in one function give `2^n` cases. Thus auto writes the copy of an argument as `arg_temp_copy`
  (equal to `temp_copy`), and the default hints do not split it: `go` stops at an
  `arg_temp_copy` goal for a class without an `NrvoMove` instance. A proof can enable the split
  with `#[local] Hint Resolve arg_temp_copy_split_B : db_skylabs_wp.`
- `temp_copy_move_C` and `arg_temp_copy_move_C` prove both cases from one goal for a class with an
  `NrvoMove` instance (`temp_copy_move`): the move gives `R t` at `y` and leaves `Rm t` at `x`,
  and destroying `Rm t` does nothing. With an instance, a call or a return does not split. An
  instance stated at the translation unit of a header applies in each translation unit that
  includes the header, because the hints need only `ModuleLe` (`sub_module`).
- In auto, a call to a function with a specification does the copies before the arguments go to
  the specification: `copy_delayed` in the call hints of `hints/invoke.v` and `hints/virtual.v`,
  and `copy_args` in `wp_materialize`. A virtual call does the copies before it reads the
  dispatch information (`vptrI`), because that information is a conjunction, which does not go
  through a copy constructor.
- Limitation (proof cost only): a callee that the automation inlines (`cpp.spec … inline`) and
  that returns such a class splits at each inlined call, with the rest of the caller as the
  continuation, unless the class has an `NrvoMove` instance.
- Limitation (proof cost only): an `NrvoMove` instance names one class. A class template (for
  example a library iterator) needs one instance for each instantiation, at a translation unit
  that contains it.

## Not in this change

Each item is a limit of completeness: the logic cannot verify some correct programs, but it stays
sound.

- **A class with a member that is not initialized** cannot be passed or returned by value, for example
  `struct Buf { int n; int len; Buf() : n(0) {} };`. The copy runs the trivial constructor, which reads
  each scalar member with `Cl2r`, and `Cl2r` needs an initialized value. An array member is the same.
  This is the rule of the logic for each copy of such an object (`Buf b2 = b1;`). By the standard, the
  temporary is initialized "as if by using an eligible trivial constructor", which reads the
  indeterminate value too ([basic.indet]). GCC and Clang copy the bytes. A program can initialize the
  member, or pass the object by reference.
- **Bit-fields**: a class with bit-fields can be passed in registers too. BRiCk cannot verify the
  constructor of such an opaque class, so the specification of the constructor stays a premise of
  the proof (SkyLabsAI/BRiCk#636).
- **`[[clang::trivial_abi]]` classes are not supported.** Clang passes them in registers although
  a copy or move constructor or the destructor is not trivial, and it copies their bits without a
  constructor. It also destroys the parameter in the callee. cpp2v prints such a class as
  `Gunsupported` (`supportedCXXRecord`), so `temp_copy_ctor` gives `TempCopyUnknown` and `temp_copy`
  is `ERROR`. The same applies to a class that does not have the attribute, but that Clang passes in
  registers because the class of a base or member has it (`trivialForCallsOnly`).
