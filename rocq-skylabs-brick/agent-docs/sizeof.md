# Where `sizeof` describes an object's storage

`sizeof(T)` is a property of the *type*. Whether an object of type `T` owns `sizeof(T)` bytes
depends on *where the object sits*. Only potentially-overlapping subobjects can own fewer.

## The rule

An object owns `sizeof(T)` bytes, tail padding included, unless it is a
**potentially-overlapping subobject**
([[intro.object]/7](https://eel.is/c++draft/intro.object#7)): a base class subobject, or a
non-static data member declared `[[no_unique_address]]`.

| Position | Owns `sizeof(T)` bytes? | Why |
|---|---|---|
| Complete object (variable, `new`, temporary) | yes | its storage is allocated for `sizeof(T)` bytes |
| Array element | yes | elements are contiguous and `sizeof(T[n]) == n * sizeof(T)` ([dcl.array], [expr.sizeof]/2); never potentially overlapping |
| Ordinary non-static data member | yes | not potentially overlapping, so it occupies `sizeof(T)` bytes that no other member of the enclosing object uses |
| `[[no_unique_address]]` member | **no** | may share its tail padding with later members, or take no bytes if it is empty |
| Base class subobject | **no** | may share its tail padding, take no bytes if empty (empty-base optimization), and excludes its virtual bases |

`[[no_unique_address]]` members behave like bases here, not like other fields.

Normative anchors (current working draft):
- [[expr.sizeof]/1](https://eel.is/c++draft/expr.sizeof#1): `sizeof` yields "the number of bytes
  occupied by a non-potentially-overlapping object of the type of its operand". This is the rule
  itself.
- [[expr.sizeof]/2](https://eel.is/c++draft/expr.sizeof#2): for a class, `sizeof` includes the padding needed
  to place objects of that type in an array. Applied to a potentially-overlapping subobject, it gives
  the size of the type, not the size of the subobject. An array of `n` elements has `n` times the size of an element.
- [[basic.types.general]/2](https://eel.is/c++draft/basic.types.general#2): the object representation of a type
  `T` is the `sizeof(T)` bytes taken up by a non-bit-field *complete* object of type `T`.
- [[basic.types.trivial]/3](https://eel.is/c++draft/basic.types.trivial#3): the underlying bytes of a trivially
  copyable object can be copied out and back only if it "is not a potentially-overlapping subobject".
- [[intro.object]/8](https://eel.is/c++draft/intro.object#8): only a potentially-overlapping subobject of class
  type can have zero size. An object of nonzero size occupies one or more bytes.
- [[intro.object]/10](https://eel.is/c++draft/intro.object#10): two non-bit-field objects with overlapping
  lifetimes occupy disjoint bytes, unless one is nested within the other, at least one is a subobject of zero
  size and their types are not similar, or both are potentially non-unique objects (such as string literals).

## How much a potentially-overlapping subobject owns (Itanium ABI)

- **Data size** (`dsize`, clang `ASTRecordLayout::getDataSize`) is the size without tail padding.
  After a potentially-overlapping subobject, the ABI may place the next field or base at offset `dsize`,
  not at `sizeof`. Exception: when the class is "POD for the purpose of layout", which is C++03 POD,
  `dsize == sizeof`. C++03 POD is not `std::is_pod`. A class with private data members, or with an empty
  base, can satisfy `std::is_pod` and still have its tail padding reused.
- **Empty classes** have `sizeof >= 1`. As potentially-overlapping subobjects they can occupy zero bytes,
  sharing an address with a subobject of a *different* type. clang reports `dsize == 1` for an empty
  struct, so `dsize == sizeof` does not by itself mean that the class owns its byte.
- **Virtual bases**: `sizeof(B)` counts the virtual bases of `B`, but a `B` base subobject does not contain them.
  It owns at most the non-virtual size (`nvsize`, clang `getNonVirtualSize`). It can also be less aligned
  than `alignof(B)`: see [`alignof.md`](alignof.md).

So a class owns `sizeof` bytes at *every* position only when `dsize == sizeof`, the class is not empty,
and, if it has virtual bases, `nvsize == sizeof`. cpp2v emits none of these facts today. It records only
`s_size` (clang `getSize()`).

## Pointers to members (Itanium ABI only)

`size_of` computes the size of a pointer to a member from the type of the member
(`abi.member_pointer_bitsize`, `syntax/abi.v`). In the
[Itanium C++ ABI](https://itanium-cxx-abi.github.io/cxx-abi/abi.html#member-pointers), a pointer to a
data member is a `ptrdiff_t`, and a pointer to a member function is a pair of a function pointer and a
`ptrdiff_t`. As clang does, BRiCk computes the size of this pair as two times the size of `ptrdiff_t`.
The class does not change the size.

**This rule is wrong for the Microsoft C++ ABI.** There, the size depends on the inheritance model that
the compiler selects for the class. These are the sizes in bytes on x86-64 (clang 22):

| ABI | Inheritance model of `C` | `int C::*` | `void (C::*)()` |
|---|---|---|---|
| Itanium | any | 8 | 16 |
| Microsoft | single | 4 | 8 |
| Microsoft | multiple | 4 | 16 |
| Microsoft | virtual | 8 | 16 |
| Microsoft | unspecified (incomplete class) | 12 | 24 |

A class with one base can have the multiple model, for example `struct C : B { virtual void f(); };` where
`B` has no virtual functions.

So cpp2v refuses each target that does not use an ABI of the Itanium family (`checkTargetLayout`,
`rocq-skylabs-cpp2v/src/ToCoq.cpp`). To support the Microsoft ABI ([BRiCk#599](https://github.com/SkyLabsAI/BRiCk/issues/599)),
one more field in `abi.t` is not sufficient: `size_of` also needs the inheritance of the class, and
it needs to know if the class was complete at the point where the compiler chose the size.

## What BRiCk relies on

Trusted, and justified by the table above:
- `o_sub σ ty i` is displaced by `i * size_of σ ty` (`semantics/ptrs.v`). This is the array stride,
  which C++ guarantees for every element type, classes included.
- `size_of` as the allocation size of complete objects (`new`, locals, temporaries).
- `tblockR ty q` (`logic/heap_pred/block.v`) is `size_of σ ty` bytes (`tblockR_raw_eq`) only when
  `tblockR_raw_type ty`, which holds when `ty` contains no class type, looking through arrays and
  qualifiers (`class_free_type`, `semantics/types.v`). An object of class-free type is never a base
  subobject. The ABI does not reuse its tail, also when it is a `[[no_unique_address]]` member.
- `type_ptr_obj_repr_byte` (`logic/pred.v`) gives `type_ptr Tbyte (p .[Tbyte ! i])` for each
  `i < size_of σ ty` only when `class_free_type ty`. The lemmas that use it have the same premise:
  `type_ptr_obj_repr`, `type_ptr_raw_type_ptrs`, `type_ptr_byte_end`, and the `blockR` transports in
  `logic/object_repr.v`. At a class type, the axiom would claim bytes that the object possibly does
  not own. These bytes can be after the end of the complete object. An example, with clang 22 on
  x86-64:
  `struct E {}; struct F {}; struct X : E {}; struct C : X, virtual E { long c; };`
  `struct P : virtual F { long p; }; struct D : P, C {};`
  The `C` base of a 32-byte `D` is at offset 16, and `sizeof(C) == 24`. Thus the claim would reach
  byte 39.

Deliberately not trusted:
- `tblockR (Tnamed cls)` is abstract and unrelated to `size_of σ (Tnamed cls)` ([BRiCk#492](https://github.com/SkyLabsAI/BRiCk/pull/492)).
  Destructors return it for *every* class object, base subobjects and `[[no_unique_address]]` members
  included, so it cannot claim `sizeof` bytes. Regression test:
  [`base_tail_padding`](https://github.com/SkyLabsAI/auto/tree/main/rocq-skylabs-auto-cpp/tests/unsound/fixed_regression_tests/base_tail_padding)
  in auto.
- `struct_to_raw`, which views a whole class object as bytes, is disabled (`logic/layout.v`, see
  [BRiCk#310](https://github.com/SkyLabsAI/BRiCk/issues/310)).
- `eval_o_base` is commented out (`semantics/ptrs.v`) because it conflicts with the disabled
  `implicit_destruct_struct` and `struct_to_raw`, which let a base claim `sizeof` bytes. It does not
  depend on sizes itself: base offsets come from clang (`getBaseClassOffset`), and `o_base` is not
  used for virtual bases.

## What would let class objects be bytes again

1. cpp2v emits `dsize`, `nvsize` and emptiness for each class (clang `getDataSize`, `getNonVirtualSize`,
   `CXXRecordDecl::isEmpty`).
2. A type-level rule: when `dsize == nvsize == sizeof` and the class is not empty,
   `tblockR (Tnamed cls)` is `blockR sizeof ** alignedR` at every position.
   `type_ptr_obj_repr_byte` then also applies to `Tnamed cls`.
3. Optionally, evidence of an object's position (complete object, array element or ordinary member).
   With it, other classes own `sizeof` bytes wherever they are not potentially overlapping.

## Portability limits

BRiCk's intended scope is the Itanium ABI. This note adds no support for other ABIs.

What carries over to every conforming C++ implementation, with the usual bit-field and lifetime
qualifications ([[expr.sizeof]](https://eel.is/c++draft/expr.sizeof)):
- Complete objects and array elements have the extent described by `sizeof`, and array stride is `sizeof(T)`.
- Potentially-overlapping subobjects do not have that full-size guarantee.
- An unconditional full-size reading of class `tblockR` therefore stays unjustified.

What does not carry over: the `dsize == nvsize == sizeof` rule in the previous section is not exported
to an ABI nobody has reviewed. Each ABI needs its own justification, because:
- Clang's Microsoft layout builder is separate from its Itanium one. Both expose `getDataSize()` and
  `getNonVirtualSize()`, but the shared names do not show that padding or ownership behave the same
  ([RecordLayoutBuilder.cpp](https://github.com/llvm/llvm-project/blob/main/clang/lib/AST/RecordLayoutBuilder.cpp)).
- Microsoft virtual inheritance uses different layout machinery, including `vbptr` and, in some cases,
  `vtordisp` ([MicrosoftCXXABI.cpp](https://github.com/llvm/llvm-project/blob/main/clang/lib/CodeGen/MicrosoftCXXABI.cpp)).
  A storage account has to cover the actual target layout.
- Microsoft layout also varies by target: Clang handles reuse of overaligned base padding differently on
  Windows ARM64 than on x64 and ARM64EC.

The review behind this note found no cross-ABI counterexample to the size-equality condition itself. The
generalization has simply not been justified. Extent, alignment and ownership are separate obligations,
and each needs its own argument for a new target.

Relative vtables and arm64e pointer authentication leave the `sizeof` distinctions above intact. They do
call for extra care if a document ever claims that raw bytes can be interpreted or moved as
virtual-table or function pointers. Keep that question apart from storage extent. See the
[Clang pointer authentication documentation](https://clang.llvm.org/docs/PointerAuthentication.html).
