# Temporaries for classes passed and returned in registers (bk42)

Claude (Anthropic) wrote this note. The code is in `logic/initializers.v` (`temp_copy`,
`pass_copy`, `pass_copies`, `temp_ctor_arg`), `logic/func.v` (`Kreturn`), `logic/call.v`
(`wp_args`), `syntax/translation_unit.v` (`temp_copy_ctor`) and cpp2v's `PrintDecl.cpp`
(`passByTemporary`). The automation is in auto's `hints/nrvo.v`, `wp_invoke.v` and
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
is one, else the copy constructor, as NRVO's move. cpp2v names an implicit constructor even if the
TU does not declare it (`--no-elaborate`). C structs and unions get `None`: C has no constructors.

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
- If the TU does not declare the constructor (`--no-elaborate`), its specification cannot be used
  and the copy case cannot be proved: incomplete, but sound. To give `Defaulted` constructors a
  meaning is a separate task.
- `ty` keeps its qualifiers for `wp_initialize` and `destroy_val`, so a `const` object is made
  `const`, and the temporary is made mutable before its destruction.
- Ownership: `wp_init_constructor` gives one `tblockR` at `y`; `destroy_val` of `x` gives back the
  storage of the temporary. Net, one object, as before.
- `pass_copy` is equal to `temp_copy` (`pass_copy_temp_copy`), but `simpl` removes it for a type
  that is not a class, so a scalar needs no hint step and no reduction of `tu`.
- `temp_copy` is stronger than the case without a copy (`temp_copy_elim`): the copy is a choice of
  the implementation.

## Where the copies happen

The standard does not put the copy in the caller or in the callee. We put each copy where Clang
moves the object through registers.

- **Returns, at the callee's exit.** Clang constructs the return value in a stack slot of the callee
  and loads it into the return register after the callee's local variables are destroyed.
  `Kreturn` (`logic/func.v`) runs after `Kcleanup` and ends with `pass_copy`. Not in `wp_return`,
  which runs before the locals are destroyed. The caller's `init_receive` stays `addr = res`: the
  caller's object is the last copy.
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

This changes three trusted definitions: `Kreturn_inner` (and so `wp_func'` and `wp_method'`), and
`wp_args`. There is no new axiom and no new heap-logic predicate. Constructors and destructors
return `void`, so their returns do not change.

## Cost and automation (auto)

- Returns: one split at the function's exit, and the continuation is the function's postcondition.
  This is the NRVO situation; the split is on by default (`temp_copy_split_B`; `temp_copy_direct_B'`
  for a class without a copy).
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

Each item gives its effect on soundness. "Incomplete" means that the logic cannot verify some
correct programs, but it stays sound. "Unsound" means that the logic can prove a property that is
false for an execution.

- **Bit-fields** (incomplete without an assumption): a class with bit-fields can be passed in
  registers too. BRiCk cannot verify the constructor of such an opaque class, so a copy needs an
  assumed constructor specification, and that assumption is trusted (SkyLabsAI/BRiCk#636).
- **`[[clang::trivial_abi]]` classes are not supported** (incomplete, sound). Clang passes them in registers although
  a copy or move constructor or the destructor is not trivial, and it copies their bits without a
  constructor. cpp2v prints such a class as `Gunsupported` (`supportedRecord`), so `temp_copy_ctor`
  gives `TempCopyUnknown` and the copy case is `ERROR`. Without the attribute, Clang passes a class
  in registers only if it has an eligible trivial copy or move constructor (with the Itanium C++
  ABI, each copy or move constructor that is not deleted must be trivial). Thus the constructor
  that cpp2v names is trivial: it copies the bits, as Clang does.
- **Copy before the destruction of the callee's local variables** (unsound for GCC and for the
  standard). The logic copies a returned object only after the callee destroys its local
  variables (`Kreturn` runs after `Kcleanup`). [class.temporary]/3 does not say when the copy
  occurs. Thus an implementation can copy at the `return` statement, before these destructions.
  The two orders give different results only if the destructor of a local variable writes to the
  returned object through a pointer. For such a program, the logic can prove a value that the
  earlier copy does not give. A test on x86-64, with `-O0` and `-O2`, gives these results:
  - Clang 22 copies at the exit of the function, after the destructors. The logic is sound for
    Clang.
  - GCC 14.2 copies before the destructors, for `return S(1);` and for NRVO candidates
    (`S s(1); return s;`). The logic is not sound for GCC.

  The test: the constructor of `S` keeps `this` in a global pointer, and the destructor of a
  local variable writes 42 through it. With Clang the caller gets 42; with GCC the caller gets 1.
  A fix: add the copy before `Kcleanup` as one more case of the conjunction.
