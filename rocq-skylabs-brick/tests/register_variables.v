(*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)
Require Import skylabs.prelude.base.
Require Import skylabs.lang.cpp.syntax.
Require Import skylabs.lang.cpp.syntax.supported.
Require Import skylabs.lang.cpp.parser.
Require Import skylabs.lang.cpp.parser.plugin.cpp2v.

(** * Register variables

    GCC does not save the register of a register variable around a call
    (<https://github.com/SkyLabsAI/BRiCk/issues/785>). So cpp2v prints a local
    register variable as [Dregister], which has no rule. *)
cpp.prog source flags "-std=c++17 --target=x86_64-linux-gnu -w" prog cpp:{{
  __attribute__((noinline)) long len(long x) { return x / 3 * x; }

  // The usual form of a system call. With GCC 12, 13 and 14 at [-O1] to [-O3],
  // [wrong(77, 1)] is 3850. With clang, and with GCC at [-O0], it is 1929. GCC
  // moves the call of [len] to the place after the write of [nr].
  static inline long call(long n, long a) {
    register long nr asm("rax") = n;
    register long x0 asm("rdi") = a;
    asm volatile("addq %%rax, %%rdi" : "+r"(x0) : "r"(nr) : "memory");
    return x0;
  }
  long wrong(long m, long c) { long q = len(m); if (c) return call(4, q); return 0; }

  void no_initializer() { register int x asm("%ebx"); asm volatile("nop" : "=r"(x)); }
  // An ordinary variable
  long ordinary(long a) { long v = a; return v; }
  template<class T> T in_template(T a) { register T v asm("r10") = a; return v; }
  long instance() { return in_template(3L); }
}}.

(** The register variables at the start of a function. *)
Definition registers (f : name) : list (localname * type * PrimString.string * bool) :=
  let of_decl d :=
    if d is Dregister x t r oe then Some (x, t, r, bool_decide (is_Some oe)) else None in
  match source.(symbols) !! f with
  | Some (Ofunction {| f_body := Some (Impl (Sseq ss)) |}) =>
      flat_map (fun s => if s is Sdecl ds then omap of_decl ds else []) ss
  | _ => []
  end.

#[local] Open Scope pstring_scope.

Goal registers "call(long, long)" = [("nr", Tlong, "rax", true); ("x0", Tlong, "rdi", true)].
Proof. by vm_compute. Qed.
Goal registers "no_initializer()" = [("x", Tint, "%ebx", false)]. Proof. by vm_compute. Qed.
Goal registers "ordinary(long)" = []. Proof. by vm_compute. Qed.
Goal registers "in_template<long>(long)" = [("v", Tlong, "r10", true)]. Proof. by vm_compute. Qed.

(** What the support report says. *)
Eval vm_compute in
  List.map (fun e => (report.input e, report.status e, report.unsupported e))
    (report.run source ["call(long, long)"; "ordinary(long)"]).

(** ** Global register variables

    They have no object: each part of the program can change the register. *)
cpp.prog global flags "-std=c++14 --target=x86_64-linux-gnu -w" prog cpp:{{
  register unsigned long sp asm("rsp");
  bool eq(unsigned long outer) { return outer == sp; }
}}.
Eval vm_compute in
  List.map (fun e => (report.input e, report.status e, report.unsupported e))
    (report.run global ["eq(unsigned long)"]).
