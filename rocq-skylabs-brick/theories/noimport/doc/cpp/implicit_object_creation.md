# Implicit object creation (P0593R6) and effective types through ownership

Written by Claude. Status: prototype and design note, 2026-12-07.

In BRiCk, the type of an object at a moment is the type of the owned
`tptsto ty q p v`. `type_ptr ty p` is persistent and stays true after the
lifetime of the object ends. This note answers three questions:

1. Which rules stay sound if `type_ptr T1 p` and `type_ptr T2 p` are true
   together for unrelated types, or if `type_ptr ty p` is true for a dead
   object?
2. What is the rule for implicit object creation in C++?
3. What does C need in addition?

Standard references are to the draft at <https://eel.is/c++draft/> (read on
2026-12-06).

## 1. Audit of `type_ptr`

### The invariant

Each rule below is sound if this invariant holds:

> The types `ty` for which `type_ptr ty p` is true at one abstract pointer `p`
> are related: the type of the object at `p`, the arrays of which that object
> is the first element (`p .[ ty ! 0 ] = p`), `Tbyte` (object representation),
> and `Trealigned` / qualified forms of these.

The tree keeps the invariant today, because each operation that gives a type
to storage gives a new abstract pointer (`wp_operand_new`,
`wp_operand_non_allocating_new`, `wp_operand_array_new` quantify over
`obj_ptr`), and a sub-object has a pointer that is different from the pointer
of its complete object.

### Model

`model/simple_pred.v` defines `type_ptr ty p` as: `p <> nullptr`,
`aligned_ptr_ty ty p`, `is_Some (size_of σ ty)`, `strict_valid_ptr p` and
`valid_ptr (p ,, o_sub σ ty 1)`. The definition has no type-specific ghost
state. In this model, two unrelated `type_ptr` facts at one pointer are not a
contradiction, and `type_ptr` of a dead object is true while the allocation is
valid. Thus no proof of `False` comes from two `type_ptr` facts by themselves.
The model does not interpret `primR_to_rawsR`, `decode_int_anyR`,
`type_ptr_o_field_type_ptr` (these are axioms also in the model), thus it says
nothing about the unsafe rows below.

### Table

"Two types" = `type_ptr T1 p` and `type_ptr T2 p` for unrelated `T1`, `T2`.
"Dead" = `type_ptr ty p` after the lifetime of the object ended.
Paths are relative to `theories/lang/cpp`.

| Rule | Uses `type_ptr` for | Two types | Dead |
| --- | --- | --- | --- |
| `type_ptr_persistent/affine/timeless`, `type_ptr_erase` (`logic/pred.v`) | structure | safe | safe (by design) |
| `type_ptr_aligned_pure`, `type_ptr_realigned` | alignment of `p` | safe: the two alignments are true | safe |
| `type_ptr_off_nonnull`, `type_ptr_nonnull`, `type_ptr_strict_valid`, `type_ptr_valid_plus_one`, `type_ptr_valid`, `type_ptr_sub_0`, `type_ptr_valid_ptr_next` | validity, non-null | safe if the storage has the size of the largest type; the creation rule must require `size_of` bytes | safe |
| `tptsto_type_ptr`, `struct_padding_type_ptr_observe`, `union_padding_type_ptr_observe`, `anyR_type_ptr_observe`, `primR_type_ptr_observe`, `uninitR`, `initializedR`, `structR`, `unionR`, `rawR_type_ptrR` | produce `type_ptr` from ownership | safe (producers) | safe |
| `type_ptr_obj_repr_byte`, `type_ptr_obj_repr`, `type_ptr_raw_type_ptrs` (`logic/object_repr.v`) | `Tbyte` typing of the bytes of the object | safe with the same size condition | safe |
| `type_ptr_o_base`, `type_ptr_o_field_type_ptr`, `type_ptr_o_sub`, `type_ptr_o_derived_inv` | typing of sub-objects at other pointers | safe: the conclusions are at `p ,, o`, and validity needs only the storage | safe |
| `ptr_congP`, `offset_ptr_congP`, `tptsto_ptr_congP_transport`, `_at_rawsR_ptr_congP_transport`, `blockR_ptr_congP_transport*`, `_at_anyR_byte_ptr_congP_transport` | byte ownership moves between pointers with the same base and offset | safe: only `Tbyte` | safe |
| **`primR_to_rawsR`, right to left** (`logic/raw.v`) | permission to read owned bytes as a value of type `ty` | **unsafe**: bytes written as `T2` are read as `T1` | **unsafe** if the bytes at `p` now hold an object of a different type; safe if the bytes are plain storage or the same type |
| **`decode_int_anyR`, `decode_uint_anyR`, right to left** | the same, for `anyR` | **unsafe**, same reason (the value is not kept, thus only with a later write and read) | same as above |
| `decode_int_primR`, `decode_uint_primR`, `_at_primR_ptr_congP_transport`, `R_ptr_congP_transport_via_rawsR`, `_at_rawable_R_*` (derived from `primR_to_rawsR`) | the same | **unsafe**, derived | same |
| `wp_union_copy`, `wp_union_self_copy` (`logic/func.v`) | give `type_ptrR mty ** rawsR` at the active member of the destination | safe: member pointers of one union are different pointers | safe; see the note on unions |
| `implicit_destruct_int/bool/nullptr/ptr/member_pointer` (`logic/layout.v`) | none; makes an object storage again | safe by themselves; they are the inverse step that a same-pointer creation rule would use | n/a |
| `end_provides_storage` (`logic/expr.v`) | none | safe: ownership moves to the storage pointer, and no ghost rule moves it back | safe |
| `wp_launder` (`logic/builtins.v`) | none; selects a `provides_storage` fact | safe: an old `provides_storage` fact gives a pointer without ownership | safe |
| `reference_to_intro/elim`, `has_type_ptr'`, `has_type_ptr_sub*` | validity and alignment | safe | safe |
| `wp_lval_subscript`, array initialization and `new[]` rules that give `type_ptrR (Tarray ..)` (`logic/expr.v`, `logic/initializers.v`) | producers | safe | safe |
| auto: `TypePtrImplies` class and its instances (`hints/ptrs/valid_type_ptr.v`), validity hints (`hints/ptrs/valid.v`), null hints (`nullptr.v`), comparison hints (`comparable.v`, `operators.v`), `realigned.v`, array and slice lemmas (`cpp/array.v`, `cpp/slice.v`, `lazy/big_sep/array.v`) | validity, alignment, non-null, sub-object typing; pointer comparison by address only | safe | safe |
| auto: `implicit_destruct_tblockR_arrayR_primR` (`hints/layout.v`) | alignment for `tblockR` | safe: consumes typed ownership | safe |
| auto: `unaligned_primR_to_big_end/little_end` (`cpp/unaligned.v`) | bytes + `type_ptr (Tnum sz Unsigned) p` give `primR` | **unsafe**, same class as `primR_to_rawsR` | same |

auto has no `Axiom`, `Parameter` or `Admitted` that contains `type_ptr`.
No hint gets pointer equality, a size, or a dynamic type from `type_ptr`.

### The unsafe case, as a program

auto, `tests/unsound/conditional/same_ptr_retyping/witness.v`. With a ghost
rule that gives storage a new type at the same pointer, this function is
proved to return 2:

```cpp
[[gnu::noinline]] long f(long* pl, long long* pll) {  // pl == pll
  set_l(pl);          // *pl = 1
  set_ll(pll);        // *pll = 2
  return get_l(pl);   // return *pl
}
```

GCC 14.2 and Clang 22 at `-O2` return 1: a `long long` store cannot change a
`long` object ([basic.lval]/11). The proof needs only the ghost rule,
`implicit_destruct_int`, `primR_to_rawsR` and the persistent
`type_ptr "long" p`. `test()` in the witness is proved `\post False` and
returns.

### Notes

- **"Right to left".** The raw-byte rules are equivalences. For example,
  `primR_to_rawsR` is
  `primR ty q v -|- Exists rs, [| raw_bytes_of_val σ ty v rs |] ** type_ptrR ty ** rawsR q rs`.
  Left to right, a typed value becomes its bytes: the proof reads the object
  representation, which is safe. Right to left, bytes and a `type_ptr ty`
  fact become a typed value: the proof gets an object of type `ty` from
  bytes. Only this direction can change the type of an object, and its only
  guard is the persistent `type_ptr ty` fact.
- **Unions.** After `a = b` for two unions with different active members,
  `type_ptr` facts for two members of `a` are true: one of them is for a dead
  object. The two member pointers are congruent in fact, but `eval_o_field`
  is an axiom for `Gstruct` only. Thus the bytes cannot move between the
  members and the unsafe rows are not reachable. Do not add `eval_o_field`
  for unions before the raw-byte rules have a guard that is not `type_ptr`.
- **Same type, dead object.** `long x; new (&x) long long;` and then
  `end_provides_storage` and `decode_int_anyR` give `anyR "long"` at `&x`
  again. The C++ standard does not have an object of type `long` there
  ([basic.life]/2.5). Compilers do not use this, because a new-expression for
  a trivial type has no code. This is a deviation from the standard that
  exists today and that this work does not change.

## 2. The rule for C++

### Standard

- [intro.object]/13: operations "implicitly create and start the lifetime of
  zero or more objects of implicit-lifetime types" if that gives the program
  defined behavior; "it is unspecified which such set of objects is created".
- [intro.object]/14: some operations produce "a pointer to a suitable created
  object".
- [intro.object]/16: an operation that begins the lifetime of an array of
  `unsigned char` or `std::byte`, and each function named `operator new` or
  `operator new[]`, create objects.
- [c.malloc]/4, /7: `aligned_alloc`, `calloc`, `malloc`, `realloc`.
- [cstring.syn]/3: `memcpy` and `memmove` create objects in the destination
  "immediately prior to copying", and return "a pointer to a suitable created
  object, if any, otherwise the value of the first parameter".
- [basic.types.general]/8, [class.prop]/8: implicit-lifetime types.
- P0593R6 rejects creation at each access, because that "removes much of the
  power of scalar type-based alias analysis", and says that a pointer
  `reinterpret_cast` does not create objects.

### Decisions

| Question | Decision | Reason |
| --- | --- | --- |
| Ghost rule or part of the operation? | Part of the specification of each creating operation. No ghost rule, no new axiom, no new predicate in the logic. | A ghost rule at the same pointer is unsound (section 1). The standard creates objects at operations only. |
| How is the angelic selection modelled? | The caller selects the type `ty` when it calls the operation (`\with (ty : type)`). | A proof knows the later uses. The selection is an existential of the prover, one for each call. |
| Same pointer or new pointer? | `malloc` family and `operator new`: the returned pointer, which is new for each call. `memcpy`/`memmove`: a new pointer `p'` with `provides_storage dst p' ty`, as `wp_operand_new`. | The destination of `memcpy` can have a type already. A new pointer keeps the invariant. The standard also returns "a pointer to a suitable created object". |
| Which types? | `implicit_lifetime_type tu ty` (`logic/implicit_object.v`): scalars, arrays of accepted types, qualified forms, classes that cpp2v marks `POD` and trivially destructible. | Decidable, and each accepted type is an implicit-lifetime type. Unions, `Trealigned` types and non-`POD` implicit-lifetime classes are not accepted in the prototype. |
| Inverse direction | Scalars: `implicit_destruct_*` (exists). Classes: the specification of `free` takes `anyR ty 1$m`. | `free` ends the lifetime of each object in the block ([basic.life]/2.5). No general `anyR (Tnamed cls) |-- tblockR` rule is necessary for this. |

The specifications (auto, `tests/implicit_object_creation/malloc_typed.v`):

```
malloc:  \with ty  \arg sz
         \require implicit_lifetime_type tu ty, size_of σ ty = Some sz, alignment
         \post{p}[Vptr p]  p = nullptr \/ p |-> anyR ty 1$m ** p |-> alignedR 16 ** p |-> mallocatedR sz
free:    \arg p  \pre{ty sz} p |-> anyR ty 1$m ** p |-> mallocatedR sz, size_of σ ty = Some sz
memcpy:  \with ty  \arg dst src n
         \require implicit_lifetime_type tu ty, size_of σ ty = Some n
         \prepost src |-> primR ty q v
         \pre dst |-> anyR (Tarray Tuchar n) 1$m ** dst |-> aligned_ofR ty
         \post{p'}[Vptr p']  provides_storage dst p' ty ** p' |-> primR ty 1$m v
```

With `ty := Tarray Tuchar sz`, the `malloc` specification is the
specification of brick-libcpp (`blockR sz 1$m`).

### `implicit_destruct_struct` and `eval_o_base`

The conflict was this. When `tblockR ty q` was a definition
(`blockR (size_of ty) q ** alignedR ..`), `implicit_destruct_struct` gave
`blockR 1` for an empty base `E` of `struct D : E { unsigned char c; }`. With
`eval_o_base` (true in the models), the base and the field `c` are at the same
offset, and the two own the same byte: `False`. `struct_to_raw` and
`raw_bytes_of_struct_wf_base` have the same defect.

`tblockR` is now a `Parameter` that is equal to `blockR` only for types
without classes (`tblockR_raw_eq`). Thus the conclusion
`tblockR (Tnamed cls) q` of `implicit_destruct_struct` does not own
`size_of` bytes any more, and the conflict does not occur with the current
axioms. But the rule also gives nothing that a client can use: no rule
changes `tblockR (Tnamed cls)` of a complete object into `blockR`. That rule
needs the data size of each class, which cpp2v does not record (see
`tblockr-open-questions.md`). The prototype does not need the rule, because
`free` takes the object.

### Soundness argument for the specifications

- The `malloc` specification gives what `new T` with trivial
  default-initialization gives (`anyR ty 1$m` at a pointer that no other rule
  gave a type to), at the pointer that `malloc` returns. A second call gives a
  second pointer.
- Worst cases examined: `ty` of size 0 (`Tarray T 0`: `anyR` is `validR`
  only); a type without `size_of` (rejected by the `\require`); a class with
  a reference member, a virtual function or a non-trivial destructor
  (rejected: not `POD`); a class with bases (`POD` classes have none in
  C++03 terms; with Clang's definition, an aggregate with a trivial base is
  possible and `anyR` then owns only the sub-objects, which is less than the
  block); a `const` type (the object cannot be written, no contradiction);
  `ty := Tarray Tuchar sz` (the old specification); two types for one call
  (not possible: one `\with` for each call).
- After `malloc` at type `T`, `implicit_destruct_*` gives bytes at `p`, and
  `decode_int_anyR` gives a `T` again. No rule gives a different type at `p`:
  the new-expression rules and the `memcpy` specification give a new pointer.
- Not covered by a mechanized argument: the specifications are assumptions of
  the client proofs, as each library specification is.

### Limits of the prototype

- **The `malloc` specification cannot be proved.** No rule of the logic
  makes `anyR ty` from bytes at the same pointer (section 1 shows that such
  a rule is unsound), thus no proof of a `malloc` body can give the
  postcondition. The specification is an assumption about the library. This
  agrees with the standards: C++ gives implicit object creation to `malloc`
  by name ([c.malloc]/4), and in C only storage from the allocation
  functions has no declared type (C11 6.5p6), thus a `malloc` that is
  written in the language cannot give out such storage.
- **The `malloc` specification creates one object.** [intro.object]/13 lets
  the operation create "zero or more objects". One object of array or class
  type gives many subobjects, but the specification cannot give two objects
  of unrelated types in one block (for example a header and then a
  payload), or objects whose types the program selects after the call.
- The type is selected at the call. An allocator that gives out parts of one
  `malloc` block for types that later calls select (an arena) cannot be
  specified. A possible extension without a new primitive is a derived,
  not duplicable predicate in the postcondition of `malloc`:
  `(blockR sz 1$m ** alignedR al) ∧ (∀ ty, [| ... |] -∗ |={⊤}=> anyR ty 1$m)`.
  The conjunction lets the proof select one time. This is not built.
- `free` takes the pointer that `malloc` returned. After `memcpy` created an
  object at a new pointer `p'`, the program must pass the storage pointer to
  `free`, or the proof must use `end_provides_storage` first. That step is a
  fancy update, and `go` stops at a call precondition, where the update is
  not available. The `memcpy` test thus returns the object and does not free
  it.
- `calloc`, `realloc`, `operator new` called as a function,
  `std::start_lifetime_as`, and `unsigned char` arrays are not done. A
  `start_lifetime_as` specification is the `memcpy` specification without
  the copy: new pointer, `provides_storage`, value from the bytes.
- The `memcpy` specification is for scalar types.
- The specifications are in a test of auto. Their place is brick-libcpp
  (`proof/cstdlib`, `proof/cstring`).

## 3. What C needs in addition

C11 6.5p6-7 (effective type) is different in three points. Each point breaks
the invariant of section 1, thus each needs the raw-byte rules changed first.

1. **A store gives allocated storage a new effective type, through the same
   pointer value.** C has no `std::launder` and no "pointer to the created
   object". The rule is `p |-> anyR T1 1$m |-- p |-> anyR T2 1$m` for storage
   without a declared type, as part of the WP of assignment in C mode (not a
   ghost rule: a ghost rule lets the proof change the type between two
   reads). With it, unrelated `type_ptr` facts collect at `p`. Then
   `primR_to_rawsR`, `decode_int_anyR` and auto's `unaligned_primR_to_*`
   must not use `type_ptr ty p` as the guard for the right-to-left direction.
   The guard that replaces it must be state that a store changes, thus it
   cannot be a persistent fact.

   **Direction from Paolo's review: a token in the place of `type_ptrR`.**
   The standards let a proof make a points-to at a *new* type only in
   connection with a write step of C. The other use of the right-to-left
   direction is to make the points-to again at the type that the object
   had before. Thus:
   - Left to right has no condition, as today.
   - Right to left takes a token that left to right gave. The token is
     not persistent and has no `Affine` instance, as `tptsto`.
   - No ghost rule makes the token. In particular there is no ghost rule
     that creates an object at the same pointer: such a rule would apply
     to C++ also, where it is not sound.
   - A new type comes only from the WP of a C store, which takes the full
     points-to at the old type. The old token is a part of that
     points-to, thus no token for the old type stays after the store.

   As an interface (a sketch, not compiled; the names are not final):

   ```coq
   (** [effective_typeR ty q]: fraction [q] of the permission to make the
       bytes at this location an object of type [ty] again. *)
   Parameter effective_typeR :
     forall `{Σ : cpp_logic} {σ : genv}, type -> cQp.t -> Rep.

   Axiom effective_typeR_timeless : forall ty q, Timeless (effective_typeR ty q).
   Axiom effective_typeR_cfractional : forall ty, CFractional (effective_typeR ty).
   (* No [Persistent] and no [Affine] instance. *)
   Axiom effective_typeR_type_ptrR : forall ty q,
     Observe (type_ptrR ty) (effective_typeR ty q).

   (** Replaces the current axiom, which has [type_ptrR ty] in the place
       of the token. *)
   Axiom primR_to_rawsR : forall ty q v,
     primR ty q v -|-
     Exists rs, [| raw_bytes_of_val σ ty v rs |] **
       effective_typeR ty q ** rawsR q rs.
   ```

   `decode_int_anyR`, `decode_uint_anyR` and auto's
   `unaligned_primR_to_*` change in the same way. `rawR`, `rawsR` and
   `blockR` do not change, which is much less than the byte points-to with
   a type index that an earlier version of this note had.

   Why this stops the unsafe case: after `long` at `p` became `long long`
   by a store, the proof has no `effective_typeR "long"` at `p`, and the
   persistent `type_ptr "long" p` is not a permission any more. For
   unions, the bytes can move to the pointer of a different member
   (`ptr_congP`), but the token of that member does not exist. Then
   `eval_o_field` for unions does not make the unsafe rows reachable.

   `type_ptr ty p` keeps its intended meaning: an object of type `ty` was
   created at pointer `p`. `model/simple_pred.v` is weaker than that
   meaning ("not null, aligned, sized, valid", with a comment "use the
   appropriate ghost state instead"), thus two unrelated `type_ptr` facts
   at one pointer are consistent there. A stronger model with object
   creation tokens is separate work. The interface axioms are proved in
   the model with all of the model, thus the validity of the end pointer
   in the right-to-left direction is not a problem of the interface.

   Open points:
   - "This storage has no declared type" is state also: the C store rule
     applies to storage from `malloc` and not to a declared object. The
     token or the allocator resource must say which it is.
   - Proofs and hints that go to bytes and back must keep the token. The
     effect on auto and on the clients is not measured.
   - With no ghost creation rule, the `malloc` specification stays an
     assumption that no proof of a `malloc` body gives.
   - The "same type, dead object" deviation of section 1 is not changed
     by the token alone.
2. **Union member access may read an inactive member** (C11 6.5.2.3p3 and
   footnote 95; GCC and Clang document it). This needs `eval_o_field` for
   unions and a read rule for `u.m` that takes the bytes of the active
   member. It is sound only through the union lvalue, not through a pointer
   to the member, thus it must be in the WP of the member access expression.
3. **Implicit destruction of structs.** C has no destructors, and
   assignment of a struct or a `free` must take an object of struct type as
   storage. This needs the storage that a struct object owns, which
   `tblockR` does not give for class types. The logic cannot state a rule
   "for C translation units": `tblockR` takes a type, and a struct from a
   shared header is the same type in a C++ translation unit, where it can
   be a base class or a `[[no_unique_address]]` member. Two options:
   - An axiom `tblockR (Tnamed cls) q -|- blockR sz q ** alignedR al` for
     types that C can define: a struct with one member or more, no base
     class, no `[[no_unique_address]]` member, and members that are also
     such types. The axiom must then be true for these types in C++ in each
     position. The C++ standard does not give this: it lets each
     potentially-overlapping subobject have less storage
     (<https://eel.is/c++draft/intro.object#7>). The Itanium ABI gives it:
     the data size of a type that is POD for the purpose of layout is its
     size, thus its tail padding is not used again. This is an ABI
     assumption. A layout probe
     (`implicit_object_creation_layout_probe.cpp`) confirms it for GCC 14.2 and Clang 22.1.8
     on x86-64 Linux (`-std=c++20` and `-std=c++23`, the same results).
     `C` is `struct C { long l; char c; }` (size 16, 7 bytes of tail
     padding), `C2` is `struct C2 { C c; int i; }`, and `N` is `C` with a
     user-provided constructor (not POD for layout). `d` is a `char`
     member after the subobject:

     | Subobject before `d` | offset of `d` | tail padding used again |
     |---|---|---|
     | base `C`; `[[no_unique_address]] C`; `[[no_unique_address]] C[1]` | 16 | no |
     | base `C2`; `[[no_unique_address]] C2` | 24 | no |
     | base `N`; `[[no_unique_address]] N` | 9 | yes |
     | `[[no_unique_address]]` member of `C` with a private member | 9 | yes |

     Thus the axiom is true on these compilers for types that C can
     define, and false for the other class types, as `tblockR` already
     assumes. The probe does not cover other targets or the MSVC ABI. An
     empty struct (a GNU C extension) is not such a type: its size is 0 in
     C and 1 in C++.
   - If that assumption is not acceptable: a resource that says the object
     is a complete object (a `complete_object` token), with the full-size
     rule only for such objects. This is a new heap predicate, and the
     constructor and destructor rules must give and take it in both
     languages.

Declared objects keep their type in C, as in C++: the rules above apply only
to storage from the allocation functions.

Calls between C and C++ need one more decision: a block that C code gave
several effective types in sequence carries several `type_ptr` facts, and
C++ code that receives the pointer can use the C++ raw-byte rules on it.
Thus the guard change of point 1 must apply to the two languages, not to C
mode only.
