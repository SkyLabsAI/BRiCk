# Temporaries for classes returned in registers (bk42)

Claude (Anthropic) wrote this note. The code is in `logic/func.v` (`return_copy`,
`temp_ctor_arg`, `Kreturn`), `syntax/translation_unit.v` (`temp_copy_ctor`) and cpp2v's
`PrintDecl.cpp` (`passByTemporary`); the automation is in auto's `hints/nrvo.v`.

## Problem

[class.temporary]/3 (current draft): when an object of type `X` is passed to or returned from a
potentially evaluated function call, and `X` is "a class type that has at least one eligible copy
or move constructor ([special]), where each such constructor is trivial, and the destructor of X
is either trivial or deleted", the implementation can create temporaries. The first temporary is
constructed from the return value; the return object is initialized from the last one "using an
eligible trivial constructor". The note says why: "This latitude is granted to allow objects to be
passed to or returned from functions in registers."

BRiCk took the callee's return object to be the caller's object (`init_receive`:
`[| addr = res |] -* Q`), so a constructor that stores `this` stored the caller's address. Gate
pass bk42 (auto `tests/unsound` row 79) proved `\post False` for a program that returns: Clang
returns `struct P { P *self; P() : self(this) {} }` in RAX.

## Which classes: the cpp2v field

`Struct`, `Union` and `Opaque` have the field `s_pass_by_temporary : option obj_name` (`u_`,
`o_`). cpp2v sets it to `Some ctor` if Clang passes the class in registers (`canPassInRegisters`,
which depends on the ABI), or if the class satisfies [class.temporary]/3: at least one copy or move
constructor that is not deleted, no non-trivial copy or move constructor, and a trivial or deleted
destructor. `ctor` is the eligible constructor that makes the copy: the move constructor if there
is one, else the copy constructor, as NRVO's move. cpp2v names an implicit constructor even if the
TU does not declare it (`--no-elaborate`). C structs and unions get `None`: C has no constructors.

`temp_copy_ctor tu ty` reads the field: `NoTempCopy`, `TempCopy ctor`, or `TempCopyUnknown` if the
class is not defined in `tu`. `TempCopyUnknown` keeps the rule monotone under `sub_module`
(`temp_copy_ctor_mono`): a larger TU can only replace it with the actual value.

## Where the copy happens

The standard does not place the copy in the caller or the callee. Clang constructs the return value
in a stack slot of the callee and loads it into the return register at the callee's exit, after the
callee's local variables are destroyed. So the copy is after all code of the callee and before any
code of the caller. We put it at the **callee's exit**: `Kreturn` (`logic/func.v`), which runs
after `Kcleanup`, ends with `return_copy`. Not in `wp_return`, which runs before the locals are
destroyed. The caller's `init_receive` stays `addr = res`: the caller's object is the last copy.

## Rule

```coq
Definition return_copy tu (rty : type) (x : ptr) (Q : ptr -> mpred) : mpred :=
  match temp_copy_ctor tu rty with
  | NoTempCopy => Q x
  | TempCopyUnknown => Q x //\\ ERROR "return_copy: the class is not defined"
  | TempCopy ctor =>
      Q x                                 (* no copy *)
      //\\
      match drop_qualifiers rty with      (* copy: x is a temporary *)
      | Tnamed cls =>
          Forall y : ptr,                 (* the result object, chosen by the implementation *)
            let ρ := Rbind return_temp x (Remp None None Tvoid) in
            wp_initialize tu ρ rty y (Econstructor ctor [temp_ctor_arg cls ctor] (Tnamed cls))
              (fun free => interp tu free (destroy_val tu rty x (Q y)))
      | _ => ERROR "return_copy: not a class"
      end
  end.
```

- The copy runs the program's own constructor through `wp_init_constructor`, as `wp_return_nrvo`
  does for NRVO, so the constructor's specification applies. The source is `x`, named
  `return_temp` in a fresh region (NRVO uses the local `x`).
- `temp_ctor_arg` gives the argument from the constructor's parameter type: `static_cast<T&&>(x)`
  for a move constructor, `static_cast<const T&&>(x)` for a copy constructor from `const T&`, `x`
  for one from `T&`. The first two are the arguments of NRVO's move, so an `NrvoMove` instance of
  the class applies here too.
- If the TU does not declare the constructor (`--no-elaborate`), its specification cannot be used
  and the copy case cannot be proved: incomplete, but sound. Giving `Defaulted` constructors a
  meaning is a separate task.
- `rty` keeps its qualifiers for `wp_initialize` and `destroy_val`, so a `const` result is made
  `const` and the temporary is made mutable before its destruction.
- Ownership: `wp_init_constructor` gives one `tblockR` at `y`; `destroy_val` of `x` takes back the
  temporary's storage. Net, one object, as before.
- This changes two trusted definitions (`Kreturn_inner`, and so `wp_func'` and `wp_method'`). No
  new axiom and no new heap-logic predicate. Constructors and destructors return `void` and are not
  affected.

## Cost and automation (auto, `hints/nrvo.v`)

- Verifying a function that returns such a class: one split at its exit, and the continuation is
  the function's postcondition. This is the NRVO situation; the split is on by default
  (`return_copy_split`; `return_copy_direct_B` for a class without a copy). The copy case runs the copy constructor and the destructor.
- `return_copy_move_C` proves both cases from one goal for a class with an `NrvoMove` instance
  (`return_copy_move`): the move gives `R t` at `y` and leaves `Rm t` at `x`, and destroying
  `Rm t` does nothing.
- A caller that uses the callee's specification is not affected.
- Limitation: a callee that the automation inlines (`cpp.spec … inline`) splits at each inlined
  call, with the rest of the caller as the continuation, so `n` such calls give `2^n` cases.
  Inlining a function with path splits is already expensive.

## Not in this change

- **By-value parameters** have the same latitude; the parameter side (`wp_arg`, `bind_vars`) still
  binds the parameter at the caller's object. This is an open soundness gap: auto `tests/unsound`
  row 90 (`byvalue_param_temp`, LIVE).
- **Bodiless specifications**: an unverified function's specification is trusted; a specification
  whose postcondition relates the result to its own address is a specification bug, not caught
  here.
- An implementation that copies *before* the callee's locals are destroyed is not modelled; it
  differs only if a local destructor writes through a pointer to the return object.
