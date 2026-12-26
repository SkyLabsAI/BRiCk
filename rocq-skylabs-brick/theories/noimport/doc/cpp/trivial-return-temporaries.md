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
`o_`). cpp2v sets it to `Some ctor` if Clang passes the class in registers (`canPassInRegisters`,
which depends on the ABI), or if the class satisfies [class.temporary]/3: at least one copy or move
constructor that is not deleted, no non-trivial copy or move constructor, and a trivial or deleted
destructor. `ctor` is the eligible constructor that makes the copy: the move constructor if there
is one, else the copy constructor, as NRVO's move. cpp2v declares the implicit constructors in
every mode, so the TU has `ctor`. C structs and unions get `None`: C has no constructors.

`temp_copy_ctor tu ty` reads the field: `NoTempCopy` (also for every type that is not a class),
`TempCopy ctor`, or `TempCopyUnknown` if the class is not defined in `tu`. `TempCopyUnknown` keeps
the rule monotone under `sub_module` (`temp_copy_ctor_mono`): a larger TU can only replace it with
the actual value.

## Rule

```coq
Definition temp_copy tu (ty : type) (x : ptr) (Q : ptr -> mpred) : mpred :=
  match temp_copy_ctor tu ty with
  | NoTempCopy => Q x
  | TempCopyUnknown => Q x //\\ ERROR "temp_copy: the class is not defined"
  | TempCopy ctor =>
      Q x                                 (* no copy *)
      //\\
      match drop_qualifiers ty with       (* copy: x is a temporary *)
      | Tnamed cls =>
          Forall y : ptr,                 (* the new object, chosen by the implementation *)
            let ρ := Rbind copy_temp x (Remp None None Tvoid) in
            wp_initialize tu ρ ty y (Econstructor ctor [temp_ctor_arg cls ctor] (Tnamed cls))
              (fun free => interp tu free (destroy_val tu ty x (Q y)))
      | _ => ERROR "temp_copy: not a class"
      end
  end.

Definition pass_copy tu ty x Q :=
  match drop_qualifiers ty with Tnamed _ => temp_copy tu ty x Q | _ => Q x end.
```

- A chain of temporaries is one copy here: the new object `y` is quantified universally.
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
  `early_destroy` destroys them. The copy has no observable effect except the address of the
  parameter (the constructor is trivial), so its position among the argument evaluations does not
  matter. `wp_args` serves every call form: function calls, member calls, operator calls, `new`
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

- **Bit-fields**: a class with bit-fields can be passed in registers too. BRiCk cannot verify the
  constructor of such an opaque class, so the specification of the constructor stays a premise of
  the proof (SkyLabsAI/BRiCk#636).
- **`[[clang::trivial_abi]]` classes are not supported.** Clang passes them in registers although
  a copy or move constructor or the destructor is not trivial, and it copies their bits without a
  constructor. cpp2v prints such a class as `Gunsupported` (`supportedRecord`), so `temp_copy_ctor`
  gives `TempCopyUnknown` and the copy case is `ERROR`. Without the attribute, Clang passes a class
  in registers only if it has an eligible trivial copy or move constructor (with the Itanium C++
  ABI, each copy or move constructor that is not deleted must be trivial). Thus the constructor
  that cpp2v names is trivial: it copies the bits, as Clang does.
