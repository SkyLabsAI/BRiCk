# Temporaries for classes returned in registers (bk42)

Status: implemented (branch `claude/bk42-trivial-return` in BRiCk and auto).
The code is in `logic/trivial_copy.v` (`pass_by_temporary`, `objval`, `valR`,
`relocate`, `Relocatable`) and `logic/call.v` (`init_receive`). Claude
(Anthropic) wrote this note.

## Problem

C++ lets an implementation copy some class objects when a function returns
them. [class.temporary]/3 (current draft): when an object of type `X` is passed
to or returned from a potentially evaluated function call, and `X` is "a class
type that has at least one eligible copy or move constructor ([special]),
where each such constructor is trivial, and the destructor of X is either
trivial or deleted", the implementation can make one or more temporaries. The
first temporary is constructed from the return value. The return object is
then initialized from the last temporary with an eligible trivial constructor.
The note says why: "This latitude is granted to allow objects to be passed to
or returned from functions in registers."

BRiCk does not model this latitude. The callee's return slot is the caller's
object:

- `wp_return` (`logic/stmt.v`) initializes a return slot `p` for every `p`.
- `wp_init_call`, `wp_init_member_call` and `wp_init_operator_call`
  (`logic/expr.v`) give the result pointer `res` to `init_receive addr res Q`
  (`logic/call.v`), which is `[| addr = res |] -* Q`.
- A prvalue that is materialized goes through `wp_init` on the temporary,
  thus also through `init_receive`. NRVO (`wp_return_nrvo`) gives the same
  result object to the same receive.
- auto passes every result through this definition:
  `unmaterialized_result_with plan (fun p => init_receive into p Q)` in
  `hints/invoke.v` and `hints/virtual.v`, and `init_receive` in
  `hints/inline_invoke.v`, `wp_invoke.v` and `templates/logic/wp_expr.v`.

Thus a constructor that stores `this` stores the address of the caller's
object. Clang returns `struct P { P *self; P() : self(this) {} }` in `RAX`. The
constructor runs on a temporary in the frame of the callee, and the caller gets
a copy of its bits. auto's gate row 79 (`tests/unsound/trivial_return_temp`)
proves `p.self == &p` and `\post False`. The binary returns on 12 of 12 builds.

## Class traits: cpp2v needs a new flag

`decl.Struct` records `s_trivially_destructible` only. It does not tell if
the copy and move constructors are trivial or deleted. Clang declares implicit
special members lazily, so the TU can lack the copy constructor of a class.
Thus BRiCk cannot compute the condition from the TU.

`Struct`, `Union` and `Opaque` have a new field `s_pass_by_temporary`
(`u_`, `o_`). cpp2v prints it after the trivially-destructible flag
(`passByTemporary` in `src/PrintDecl.cpp`):

- `true` if Clang passes the class in registers (`canPassInRegisters`, which
  depends on the ABI), or if the class satisfies the condition of
  [class.temporary]/3 (`!hasNonTrivialCopyConstructor()`,
  `!hasNonTrivialMoveConstructor()`, and a trivial or deleted destructor).
  The second rule also requires one copy or move constructor that is not
  deleted; without one, the object is always built in place. Dependent and
  incomplete classes, C structs and C unions get `true`.
- The flag can be `true` when the exact answer is `false`. That is sound
  because it only adds behaviors. The flag must never be `false` when the
  exact answer is `true`.
- cpp2v rejects `[[clang::trivial_abi]]` classes already, so the flag does
  not have to model the ABI extensions of Clang.

Unions and opaque records use the same function. `valR` is `False` for an
opaque record, so a call that returns an opaque record that can be passed
by temporary is stuck in the copy case.

## Rule shape (BRiCk)

```coq
Definition init_receive (tu : translation_unit) (ty : type)
    (addr res : ptr) (Q : epred) : mpred :=
  if pass_by_temporary tu ty then
    ([| addr = res |] -* Q) //\\ relocate (drop_qualifiers ty) res addr Q
  else
    [| addr = res |] -* Q.

Definition relocate (ty : type) (src dst : ptr) (Q : mpred) : mpred :=
  Exists (c : bool) (ov : objval),
    let q := cQp.mk c 1 in
    src |-> valR q ty ov ** (dst |-> valR q ty ov -* Q).
```

- The first branch is the current rule: the result object is `addr`.
- `relocate ty src dst Q` copies the object at `src` into `dst` with the
  eligible trivial constructor. Then the lifetime of `src` ends (its
  destructor is trivial, or deleted and thus never called) and the
  abstract machine gets the storage of `src` back.
- A chain of temporaries ([class.temporary]/3.4) gives the same states as
  one copy, because each intermediate temporary is dead after the next
  copy and no program pointer can refer to it. Thus one `relocate` step is
  sufficient. The design note of the implementation PR must include this
  argument.
- The type `ty` and the TU are new parameters. The three `wp_init_*call`
  axioms already have the type of the call expression.

### Meaning of `relocate`

BRiCk has no rule that copies the object representation of a class
(`wp_union_copy` does this for unions only). There are two options:

We use a defined, member-wise copy. `valR q ty ov` is the ownership of an
object of type `ty` whose scalar subobjects have the values in the tree
`ov`. Its shape follows `anyR`: `structR` and each base and field for a
class, `unionR` and the active member for a union, `arrR` for an array, and
`tptsto_fuzzyR` for a scalar (thus an uninitialized member copies as `Vundef`, and
a pointer keeps its provenance). It is `False` for a class with a vtable and
for an opaque record. The recursion is on `ov`, so `valR` needs no fuel.

`relocate` takes full ownership (`1`, possibly `const`) of the source, and
gives the same ownership of the destination. A trivial copy constructor and
the member-wise copy have the same meaning ([class.copy.ctor]). The only TCB
change is the modified receive axioms. There is no new axiom.

Worst-case instantiations that we checked: the prover chooses `c` and `ov`,
but must own `src |-> valR` with that `ov`, and gets back exactly that
`ov` at `dst`; a fraction below 1 is not possible, so no other owner of the
dead source remains; `src = dst` gives back what it takes; an empty class
gives only `structR`; a class with virtual functions or an opaque record
gives `False`.

## auto: hints with one continuation

The `//\\` must not split the proof of the caller. The continuation `Q` is
the rest of the caller, and a split at each call makes the proof cost
exponential in the number of calls. Two derived lemmas remove both cases
with one continuation (`logic/call.v`):

```coq
Lemma init_receive_relocate tu ty R `{!Relocatable R (drop_qualifiers ty)}
    (addr res : ptr) Q :
  res |-> R ** (addr |-> R -* Q) |-- init_receive tu ty addr res Q.

Lemma init_receive_take tu ty cls (addr res : ptr) q Q :
  drop_qualifiers ty = Tnamed cls -> cQp.frac q = 1%Qp ->
  take_valR q (Tnamed cls) res (fun ov => addr |-> valR q (Tnamed cls) ov -* Q)
  |-- init_receive tu ty addr res Q.
```

`Relocatable R ty` says that `src |-> R` is `src |-> valR … ov` for some
`ov`, and that `dst |-> valR … ov` gives back `dst |-> R`.
`take_valR q ty p k` is `∃ ov, p |-> valR q ty ov ** k ov`.

The hints are in auto's `hints/invoke.v`, in this order:

1. `init_receive_direct_B'`: if `pass_by_temporary` computes to `false`, the
   rule is the old one.
2. `init_receive_relocate_C`: if the context has `res |-> R` and type class
   search finds `Relocatable`, move `R` to `addr`.
3. `init_receive_struct_mut_B` / `_const_B`: for a struct, ask for
   `res |-> structR cls 1` (a goal atom, so a lazily unfolded class `Rep`
   such as one from `cpp.class … dataclass` gives it), then take each slot
   in turn. A scalar slot consumes `primR`, `tptsto_fuzzyR` or `tptstoR`,
   so its value comes from the atom and `go` chooses nothing; an `anyR`
   slot gives the continuation for every value. A class slot recurses. The whole source is taken before the destination is given, as
   `relocate` requires. Then `go` opens `addr |-> valR …` with forward hints
   into `structR` and `tptsto_fuzzyR` atoms, and the existing hints turn
   these back into `primR`.

The cost at each call is linear in the number of scalar subobjects of the
result. A `Rep` that refers to its own address gives no `Relocatable`
instance, and its fields cannot be taken without that reference, so `go`
does not prove the bk42 witness: the copy in the caller holds the old
address, which the logic does not identify with the caller's object.

`Relocatable` instances are needed for abstract `Rep`s that do not unfold
to their fields (a `Parameter`, or a `Rep` that does not own the fields),
for locked `Rep`s that should stay folded (brick-libcpp's vector iterator
`R_base`), and for unions and arrays. An instance for a class `Rep` can take
its layout as premises (`glob_def`, `has_vtable`, `struct_slots`, the
fraction); auto computes these from the translation unit.
## Client cost

The scan below uses the client ASTs of a full build of 2026-11-30 (747 TUs
in bhv, NOVA, brick-libcpp and brick-libgtest). It is an approximation: a
class counts if it is trivially destructible, has no virtual functions, and
has no copy or move constructor in its TU with a body other than `Defaulted`.

- 1,319 functions return such a class by value. 1,130 of them are called
  in 460 of the 747 TUs. These functions return 235 different classes.
- The classes that are returned most frequently: bhv `Range<...>`,
  `std::integral_constant`, `Msc::DisjointAllocator`, `Dlist` and
  `Intrusive::List` iterators, `std::chrono::duration`,
  `std::strong_ordering`, `Little_endian<T>` and `Big_endian<T>`, `ForeignPtr`,
  `Uuid`, `Bson`; NOVA `Nova::MemCred`, `Nova::ObjCred`, `Capability`,
  `Memattr`, `Mtd`.
- At least 32 of these functions have a `cpp.spec` in client proofs (the
  match is on names, thus this is a lower bound; inline specs are not
  counted). Examples: NOVA `Space_obj::lookup` (returns
  `v |-> capability.R 1$m cap`), `Memattr::{dev,gfx,ram}`, the `mtd`
  accessors of the syscall classes; bhv `Range::{intersection,split,...}`,
  `RangeAllocator::alloc`, `Uuid::null`, `DlistInternal::{begin,end}`, the
  endian wrappers.

Address identity: the specs we examined give a value Rep for the result
(for example `capability.R`), not a Rep that depends on its own address.
Thus we expect almost no client proof to depend on `addr = res`.

With the struct hint, a result that unfolds to `structR` and its fields
needs no client change. The remaining client cost is:

- a `Relocatable` instance for each abstract Rep that a spec returns by
  value and that does not unfold to its fields (NOVA's `capability.R` is a
  `Parameter`; auto-docs' forward-list `itR` does not own its fields);
- the cpp2v flag changes every `Build_Struct` in the generated ASTs. All
  ASTs are generated again, and the tests and the clients that construct
  `Struct` values by hand change.

In the auto and auto-docs tests, three proofs stopped at `init_receive`
before the struct hint, and one (`itR`) needed an instance after it.

## Not in this change

- By-value **parameters**. [class.temporary]/3 also lets the implementation
  copy an argument into the parameter object, and Clang passes such
  classes in registers. The parameter side (`wp_arg`, `bind_vars`) has the
  same problem and needs its own reproducer.
- Scalars: [class.temporary]/3.1 covers them too, but a scalar result has no
  address that the program can see before the copy.
- Bit-field classes are opaque records: their flag is `true`, but `valR` is
  `False` for them, so a call that returns one by value is stuck. A value
  predicate for opaque records (for example over their bytes) would fix it.
- The take hints match a field atom only at the (erased) type of the slot:
  a field written as `ptrR<"const char">` stops `go`.

## Work

1. cpp2v and BRiCk: the flag, `pass_by_temporary`, `valR`, `relocate`,
   `Relocatable`, and the new `init_receive`. Done.
2. auto: the hints, and row 79 as a compiled regression under FIXED. Done.
3. auto-docs: an instance for the abstract iterator `Rep` of the
   forward-list demo. brick-libcpp: a proved instance for the vector
   iterator `R_base`. Done.
4. bhv, NOVA: instances for abstract Reps returned by value, if the builds
   show stops. See the pull requests.
