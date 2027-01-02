# The bits of a NaN

A NaN has many bit patterns: a sign, the bit that tells quiet from signalling, and a payload. This
page says what BRiCk's rules say about them, and why.

> Written by Claude, 2026-12-30. The measurements are for x86-64 with Clang 22.1.8 and GCC 15.2.0, if
> the text does not say otherwise.

## The rules

| Step | Rule | Where |
|---|---|---|
| An operation or a conversion gives a NaN | The postcondition must hold for each NaN of the type (`float_result`) | `wp_operand_binop`, `wp_operand_unop`, `wp_operand_cast_float`, `wp_lval_bop_assign` in `logic/expr.v` |
| A load of a NaN | The same (`load_result`): two loads of one object can give two NaNs | `wp_operand_cast_l2r` in `logic/expr.v` |
| The bytes of a stored NaN | There is no view as bytes, in either direction | `primR_to_rawsR` in `logic/raw.v` |
| The storage of a NaN | It is available, with the value forgotten | `primR_to_blockR` in `logic/raw.v` |

An assignment, an argument and a return have no rule of their own: they use the result of a load or of
an operation.

The rules for atomic operations (`logic/atomics.v`) do not use `float_result`:

- `__atomic_load_n` and `__atomic_exchange_n`: Clang refuses them for a floating-point type.
- `__atomic_exchange`: Clang accepts it for `float`. The rule says that it copies the exact bits between
  objects. A program sees these bits only through loads, which can give each NaN. In two programs,
  Clang and GCC did not change the bits in the exchange itself.

`float_result` is an equivalence, and the operations respect it: for related operands, `add`, `sub`,
`mul`, `div`, `opp` and `cast` give related results, and the comparisons give equal results
(`float_result_add`, `float_result_compare`, etc. in `semantics/values.v`).

### Why loads and not only operations

`*a = x - x;` selects one NaN for `*a`. With Clang at `-O1` and higher, a program that prints `*a` two
times can print `-nan` and then `nan`. If the rule for a load gave the value of the object, and `printf`
had the natural specification "print this value", then a proof could conclude that the program prints
the same text two times.

It is not sufficient to say that no rule makes the bits visible: a specification of an output
function makes them visible.

### Why a NaN has no bytes

The bytes have the same problem: two loads of one byte can give two integers. Bytes that are opaque but
constant (a name for each byte, with no integer value) are not sufficient. A program can store one byte
two times in a buffer and write the buffer to a file. With the natural specification "write these
bytes", a proof could conclude that the two bytes in the file are equal.

### The model

In `model/opsem`, the step `KFany_nan` follows the load of an object with a floating-point type. The rule
for loads is proved for this machine. `primR_to_rawsR` and `primR_to_blockR` are axioms. Both follow from
the former `primR_to_rawsR`, which had no premise; thus this design assumes less than before.

In the complete machine, this step also follows `va_arg` at a floating-point type. The logic has no rule for
`va_arg`; such a rule must use `load_result`.

## What compilers do

| Behaviour | Example | Seen with |
|---|---|---|
| Two operations with equal operands give different NaNs | `inf - inf` is `0xffc00000` at `-O0`, and `0x7fc00000` at `-O1` | Clang |
| An operation keeps a signalling NaN | `x * 1.0f` becomes `x` | Clang at `-O1`, GCC |
| A load gives other bits than the object has | `*a = x - x; if (x == INFINITY) return *a;` | Clang at `-O1` (SkyLabsAI/BRiCk#802) |
| Two loads of one byte give different integers | the same pattern | Clang at `-O1` (SkyLabsAI/BRiCk#802) |
| `*b = *a`, an argument and `memcpy` give other bits | the same pattern | GCC 9.4 at `-O1`; not GCC 15.2.0 |
| A copy changes a signalling NaN to a quiet one | each copy through an x87 register | i386, `-mno-sse`, `-mfpmath=387` |

The third and the fourth row have the same cause: InstCombine computes `x - x` again, for one use of the
value only. LLVM's own rules do not permit this.

## What the specifications say

| Source | When are the bits selected? | Can they change after that? |
|---|---|---|
| [LLVM Language Reference](https://llvm.org/docs/LangRef.html#floatnan) | At the operation. The sign is any sign; the payload comes from an operand, or is zero | No |
| [Rust RFC 3514](https://rust-lang.github.io/rfcs/3514-float-semantics.html) | At the operation, with the same set as LLVM | No: "a stable bit pattern" |
| [WebAssembly](https://webassembly.github.io/spec/core/exec/numerics.html) | At the operation, from a set | Not examined |
| [CompCert](https://xavierleroy.org/publi/floating-point-compcert.pdf) | At the operation: one function for each target | No |
| [VCFloat](https://github.com/VeriNum/vcfloat) | At the operation: a parameter (`Nans`). Its relation `feq` relates all NaNs, and also infinities | Not examined |
| [C23, draft N3220](https://www.open-std.org/jtc1/sc22/wg14/www/docs/n3220.pdf) | Also at a store: 6.2.6.1p8 does not say which representation of a value a store uses. F.3 paragraph 4 lets an assignment be a conversion | Not without a store (6.2.4: an object "retains its last-stored value") |

I did not find a rule for C++.

BRiCk permits more than each of these sources, because it must be sound for the programs that Clang
makes now. SkyLabsAI/BRiCk#803 asks for constant bytes again, and lists the conditions.

## Limits

- *Incomplete, sound:* a program that reads, compares, copies or makes the bytes of a NaN has no proof.
  Examples are `memcpy` and `memcmp` on a NaN, an `isnan` that copies a `double` to an integer, NaN
  boxing, and the copy of a union whose active member is a NaN.
- *Incomplete, sound:* a specification that says that a function returns its argument unchanged needs
  `float_result`, or a precondition that the argument is not a NaN.
- *Trusted:* a specification with no proof, such as one for `signbit`, must agree with the bits that the
  function gets, not with the bits of the object that the program loaded.
- *Unsound, not only for NaNs:* x87 registers also change values that are not NaNs, because they keep
  more precision. cpp2v refuses i386, but it does not check `-mno-sse` and `-mfpmath=387`.
