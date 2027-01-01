(*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)
(** Test: the ABI record contains how the compiler can round floating-point
    operations ([abi.fp_mode], [abi.float16_excess]). *)
Require Import skylabs.lang.cpp.parser.
Require Import skylabs.lang.cpp.parser.plugin.cpp2v.
Require Import skylabs.lang.cpp.semantics.

#[local] Definition mode (tu : translation_unit) : abi.fp_mode_t * bool :=
  (tu.(abi).(abi.fp_mode), tu.(abi).(abi.float16_excess)).

(** ** Options *)
cpp.prog default flags "-std=c++23 --target=x86_64-linux-gnu" prog cpp:{{
float f(float a, float b, float c) { return a * b + c; }
}}.
Goal mode default = (abi.Fp_contract, true). Proof. vm_compute. reflexivity. Qed.

cpp.prog off flags "-std=c++23 --target=x86_64-linux-gnu -ffp-contract=off" prog cpp:{{
float f(float a, float b, float c) { return a * b + c; }
}}.
Goal mode off = (abi.Fp_strict, true). Proof. vm_compute. reflexivity. Qed.

cpp.prog fast_contract flags "-std=c++23 --target=x86_64-linux-gnu -ffp-contract=fast" prog cpp:{{
float f(float a, float b, float c) { return a * b + c; }
}}.
Goal mode fast_contract = (abi.Fp_contract, true). Proof. vm_compute. reflexivity. Qed.

cpp.prog fast_math flags "-std=c++23 --target=x86_64-linux-gnu -ffast-math" prog cpp:{{
float f(float a, float b, float c) { return a * b + c; }
}}.
Goal mode fast_math = (abi.Fp_relaxed, true). Proof. vm_compute. reflexivity. Qed.

(** One part of -ffast-math, with -ffp-contract=off. *)
cpp.prog no_nans flags "-std=c++23 --target=x86_64-linux-gnu -ffp-contract=off -fno-honor-nans" prog cpp:{{
bool f(float a) { return a != a; }
}}.
Goal mode no_nans = (abi.Fp_relaxed, true). Proof. vm_compute. reflexivity. Qed.

cpp.prog eval_double flags "-std=c++23 --target=x86_64-linux-gnu -ffp-contract=off -ffp-eval-method=double" prog cpp:{{
float f(float a, float b, float c) { return a + b + c; }
}}.
Goal mode eval_double = (abi.Fp_relaxed, true). Proof. vm_compute. reflexivity. Qed.

(** ** The precision of [_Float16] depends on the target and on an option of
    Clang. *)
cpp.prog x86_fp16 flags "-std=c++23 --target=x86_64-linux-gnu -ffp-contract=off -mavx512fp16" prog cpp:{{
}}.
Goal mode x86_fp16 = (abi.Fp_strict, false). Proof. vm_compute. reflexivity. Qed.

cpp.prog arm flags "-std=c++23 --target=aarch64-linux-gnu -ffp-contract=off" prog cpp:{{
}}.
Goal mode arm = (abi.Fp_strict, true). Proof. vm_compute. reflexivity. Qed.

cpp.prog arm_fp16 flags "-std=c++23 --target=aarch64-linux-gnu -ffp-contract=off -march=armv8.2-a+fp16" prog cpp:{{
}}.
Goal mode arm_fp16 = (abi.Fp_strict, false). Proof. vm_compute. reflexivity. Qed.

cpp.prog no_excess flags "-std=c++23 --target=x86_64-linux-gnu -ffp-contract=off -Xclang -ffloat16-excess-precision=none" prog cpp:{{
}}.
Goal mode no_excess = (abi.Fp_strict, false). Proof. vm_compute. reflexivity. Qed.

(** ** A pragma or an attribute for one function changes the mode of the unit,
    also in a template. *)
cpp.prog pragma_contract flags "-std=c++23 --target=x86_64-linux-gnu -ffp-contract=off" prog cpp:{{
template<typename T> T f(T a, T b, T c) {
#pragma clang fp contract(fast)
  return a * b + c;
}
float g(float a) { return f(a, a, a); }
}}.
Goal mode pragma_contract = (abi.Fp_contract, true). Proof. vm_compute. reflexivity. Qed.

cpp.prog pragma_reassociate flags "-std=c++23 --target=x86_64-linux-gnu -ffp-contract=off" prog cpp:{{
struct S { float x = []{
#pragma clang fp reassociate(on)
  float a = 1; a += 1; return a; }(); };
S s;
}}.
Goal mode pragma_reassociate = (abi.Fp_relaxed, true). Proof. vm_compute. reflexivity. Qed.

(** Clang uses contraction in a function with the attribute [optnone]
    (llvm/llvm-project#241270). *)
cpp.prog optnone flags "-std=c++23 --target=x86_64-linux-gnu -ffp-contract=off" prog cpp:{{
__attribute__((optnone)) float f(float a, float b, float c) { return a * b + c; }
}}.
Goal mode optnone = (abi.Fp_contract, true). Proof. vm_compute. reflexivity. Qed.

(** The options of a conversion. *)
cpp.prog pragma_cast flags "-std=c++23 --target=x86_64-linux-gnu -ffp-contract=off" prog cpp:{{
#pragma float_control(push)
#pragma float_control(precise, off)
static inline float narrow(double d) { return (float)d; }
#pragma float_control(pop)
bool f(double d) { return narrow(d) != narrow(d); }
}}.
Goal mode pragma_cast = (abi.Fp_relaxed, true). Proof. vm_compute. reflexivity. Qed.

(** An attribute can remove the half-precision instructions for one function,
    but not add them for the others. *)
cpp.prog remove_fp16 flags "-std=c++23 --target=x86_64-linux-gnu -ffp-contract=off -mavx512fp16" prog cpp:{{
__attribute__((target("avx2"))) __attribute__((target("no-avx512fp16"))) bool f(_Float16 x, _Float16 y) { return x * x == y; }
}}.
Goal mode remove_fp16 = (abi.Fp_strict, true). Proof. vm_compute. reflexivity. Qed.

cpp.prog add_fp16 flags "-std=c++23 --target=x86_64-linux-gnu -ffp-contract=off" prog cpp:{{
__attribute__((target("avx512fp16"))) bool f(_Float16 x, _Float16 y) { return x * x == y; }
}}.
Goal mode add_fp16 = (abi.Fp_strict, true). Proof. vm_compute. reflexivity. Qed.

(** ** Modes that the rules cannot describe *)
Fail cpp.prog round_up flags "-std=c++23 --target=x86_64-linux-gnu" prog cpp:{{
#pragma STDC FENV_ROUND FE_UPWARD
float f(float a) { return a * a; }
}}.

Fail cpp.prog flush_denormals flags "-std=c++23 --target=x86_64-linux-gnu -fdenormal-fp-math=preserve-sign" prog cpp:{{
float f(float a) { return a * a; }
}}.
