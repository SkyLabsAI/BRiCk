(*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)
Require Import skylabs.prelude.base.
Require Import skylabs.lang.cpp.syntax.
Require Import skylabs.lang.cpp.parser.
Require Import skylabs.lang.cpp.parser.plugin.cpp2v.

(** * Assembly blocks

    cpp2v must print two blocks that can behave differently as different
    [Sasm] statements: a specification of a block ([asm_spec]) applies to each
    block with the same code, operand signature and clobbers. *)
cpp.prog source flags "-std=c++17 --target=x86_64-linux-gnu -w -fheinous-gnu-extensions" prog cpp:{{
  void operands(int x) {
    int y;
    asm volatile("mov %1, %0" : "=r"(y) : "r"(x) : "cc", "memory");
    asm volatile("inc %0" : "+r"(y));
    asm volatile("movl %1, %%eax; movl %%eax, %0" : "=m"(y) : "m"(x) : "eax");
    asm volatile("mov %1, %0" : "=r"(y) : "rm"(x));
    asm volatile("inc %0" : "=r"(y) : "0"(x));
  }

  // The same code, and the names of the inputs swapped.
  void named_ab(int x, int y) {
    int r;
    asm volatile("mov %[a], %0; sub %[b], %0" : "=&r"(r) : [a] "r"(x), [b] "r"(y));
  }
  void named_ba(int x, int y) {
    int r;
    asm volatile("mov %[a], %0; sub %[b], %0" : "=&r"(r) : [b] "r"(x), [a] "r"(y));
  }
  // [[o]] can be a name, and a constraint that refers to a name.
  void named_match(int x) {
    int y;
    asm volatile("inc %[o]" : [o] "=r"(y) : "[o]"(x));
  }

  // The register of a register variable.
  void in_r10(long n, long a) {
    long r;
    register long v asm("r10") = a;
    asm volatile("syscall" : "=a"(r) : "a"(n), "r"(v) : "rcx", "r11", "memory");
  }
  void in_r8(long n, long a) {
    long r;
    register long v asm("%r8") = a;
    asm volatile("syscall" : "=a"(r) : "a"(n), "r"((v)) : "rcx", "r11", "memory");
  }
  void out_r10() {
    register long v asm("r10");
    asm volatile("nop" : [o] "=r"(v));
  }
  // Compilers can give a different meaning to a number.
  void in_38(long a) {
    register long v asm("38") = a;
    asm volatile("nop" :: "r"(v));
  }
  // GCC can use another register for another expression than the variable, and
  // for a constant variable. Clang uses the register of the variable for the
  // first two operands.
  void other_register(long a) {
    register long v asm("r10") = a;
    register const long c asm("r10") = 7;
    asm volatile("nop" :: "r"((unsigned long)v), "r"(c), "r"((int)v), "r"(v + 1));
  }
  // For GCC, these operands are not in the register: a member of a closure, and
  // an object whose address is in the register.
  void captured(long a) {
    register long v asm("r10") = a;
    auto l = [v]() { asm volatile("nop" :: "r"(v)); };
  }
  void reference(long &a) {
    register long &v asm("r10") = a;
    asm volatile("nop" :: "r"(v));
  }
  // The text after [#] in a constraint is a comment.
  void comment(long a) {
    register long v asm("r10") = a;
    asm volatile("nop" :: "r#"(v), "r# {r10}"(a));
  }

  // In basic [asm] only, [%] is an ordinary character. With GCC, basic [asm] can
  // access all memory, but not with clang, so there is no clobber.
  void basic() { asm("nop # %rax {a|b}"); }
  void extended() { asm("nop # %%rax {a|b}" : : ); }
  void basic_empty() { asm(""); }

  void no_outputs(int x) { asm("nop" :: "r"(x)); }
  void not_volatile(int x) { int y; asm("mov %1, %0" : "=r"(y) : "r"(x)); }
  void jumps() { asm goto("jmp %l0" :::: L); L: ; }

  struct BF { unsigned b : 3; };
  void bitfield_in(BF &s) { asm volatile("nop" :: "r"(s.b)); }
  void bitfield_out(BF &s) { asm volatile("nop" : "=r"(s.b)); }
  // An extension of clang ([-fheinous-gnu-extensions]).
  void cast_out(int x) { asm volatile("nop" : "=r"((int)x)); }

  // Clang and GCC accept classes. A prvalue of class type has no value.
  struct C { int x; C(int); };
  void class_glvalue(C &c) { asm volatile("nop" :: "m"(c)); }
  void class_prvalue() { asm volatile("nop" :: "r"(C(1))); }

  int set(int &x);
  // With clang, the block gets the value of [x] before the call.
  void read_write_call(int x) {
    asm volatile("addl %1, %0" : "+r"(x) : "r"(set(x)));
  }
  // With GCC, both operands are 2.
  void two_effects(int x) { asm volatile("nop" :: "r"(x = 1), "r"(x = 2)); }
  // With clang 22, there is no call.
  void immediate(int x) { asm volatile("nop" :: "I"((set(x), 5))); }
  // GCC evaluates the bounds of all arrays in the operand of [sizeof].
  void vla(int x) {
    asm volatile("nop" :: "r"(sizeof(int (*)[x++])));
    asm volatile("nop" :: "r"(sizeof(sizeof(int[x++]))));
    asm volatile("nop" :: "r"(sizeof((int (*)[x++])nullptr)));
  }
  void pure(int *p, int x) {
    asm volatile("nop" : "+r"(*p) : "r"(x + p[x]), "r"(x > 0 ? x : -x));
    asm volatile("nop" : "=m"(*reinterpret_cast<char (*)[4]>(p)) : "i"(sizeof(*p)));
    asm volatile("nop" :: "m"(static_cast<const int &>(x + 1)));
  }
}}.

(** The blocks at the top level of a function: the code, the keyword
    <<volatile>>, the constraints of the outputs and of the inputs, and the clobbers. *)
Definition blocks (f : name) :
    list (PrimString.string * bool * list ident * list ident * list ident) :=
  match source.(symbols) !! f with
  | Some (Ofunction {| f_body := Some (Impl (Sseq ss)) |}) =>
      omap (fun s =>
        if s is Sasm code v ins outs clobbers then
          Some (code, v, outs.*1, ins.*1, clobbers)
        else None) ss
  | _ => []
  end.

#[local] Open Scope pstring_scope.

Goal blocks "operands(int)" =
  [ ("mov %1, %0", true, ["=r"], ["r"], ["cc"; "memory"])
  ; ("inc %0", true, ["+r"], [], [])
  ; ("movl %1, %%eax; movl %%eax, %0", true, ["=m"], ["m"], ["eax"])
  ; ("mov %1, %0", true, ["=r"], ["rm"], [])
  ; ("inc %0", true, ["=r"], ["0"], []) ].
Proof. by vm_compute. Qed.

Goal blocks "named_ab(int, int)" = 
  [("mov %[a], %0; sub %[b], %0", true, ["=&r"], ["[a] r"; "[b] r"], [])].
Proof. by vm_compute. Qed.
Goal blocks "named_ba(int, int)" = 
  [("mov %[a], %0; sub %[b], %0", true, ["=&r"], ["[b] r"; "[a] r"], [])].
Proof. by vm_compute. Qed.
Goal blocks "named_match(int)" = [("inc %[o]", true, ["[o] =r"], ["[o]"], [])].
Proof. by vm_compute. Qed.

Goal blocks "in_r10(long, long)" =
  [("syscall", true, ["=a"], ["a"; "{r10} r"], ["rcx"; "r11"; "memory"])].
Proof. by vm_compute. Qed.
Goal blocks "in_r8(long, long)" =
  [("syscall", true, ["=a"], ["a"; "{%r8} r"], ["rcx"; "r11"; "memory"])].
Proof. by vm_compute. Qed.
Goal blocks "in_38(long)" = [("nop", true, [], ["{38} r"], [])].
Proof. by vm_compute. Qed.
Goal blocks "out_r10()" = [("nop", true, ["[o] {r10} =r"], [], [])].
Proof. by vm_compute. Qed.
Goal blocks "other_register(long)" = [("nop", true, [], ["r"; "r"; "r"; "r"], [])].
Proof. by vm_compute. Qed.

Goal blocks "reference(long&)" = [("nop", true, [], ["r"], [])].
Proof. by vm_compute. Qed.

Goal blocks "comment(long)" = [("nop", true, [], ["{r10} r#"; "r# {r10}"], [])].
Proof. by vm_compute. Qed.

Goal blocks "basic()" = [("nop # %%rax %{a%|b%}", false, [], [], [])].
Proof. by vm_compute. Qed.
Goal blocks "extended()" = [("nop # %%rax {a|b}", false, [], [], [])].
Proof. by vm_compute. Qed.

Goal blocks "basic_empty()" = [("", false, [], [], [])].
Proof. by vm_compute. Qed.

Goal blocks "no_outputs(int)" = [("nop", false, [], ["r"], [])].
Proof. by vm_compute. Qed.
Goal blocks "not_volatile(int)" = [("mov %1, %0", false, ["=r"], ["r"], [])].
Proof. by vm_compute. Qed.
Goal blocks "jumps()" = [].
Proof. by vm_compute. Qed.
