(*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)
Require Import skylabs.prelude.base.
Require Import skylabs.lang.cpp.syntax.
Require Import skylabs.lang.cpp.syntax.asm.
Require Import skylabs.lang.cpp.syntax.supported.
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
  void not_volatile_mem(int &x, const int &y) { asm("nop" : "+m"(x) : "m"(y)); }
  void jumps() { asm goto("jmp %l0" :::: L); L: ; }

  struct BF { unsigned b : 3; };
  void bitfield_in(BF &s) { asm volatile("nop" :: "r"(s.b)); }
  void bitfield_out(BF &s) { asm volatile("nop" : "=r"(s.b)); }
  // An extension of clang ([-fheinous-gnu-extensions]).
  void cast_out(int x) { asm volatile("nop" : "=r"((int)x)); }
  void cast_in(int x) { asm volatile("nop" :: "m"((int)x)); }

  // Clang and GCC accept classes. A prvalue of class type has no value.
  struct C { int x; C(int); };
  void class_glvalue(C &c) { asm volatile("nop" :: "m"(c)); }
  void class_prvalue() { asm volatile("nop" :: "r"(C(1))); }
  void not_volatile_class(C &c) { asm("nop" : "=m"(c)); }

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

  // GCC can compute the address of an output in a register after the block.
  struct T { long x, y; void outputs_this(T *q); };
  long global;
  void outputs_ok(long *p, long x, unsigned long y) {
    static long s;
    asm volatile("nop" : [a] "=r"(x), [m] "=&r"(y));
    asm volatile("nop" : "+r"(p), "+m"( *p));
    asm volatile("nop" : [r] "=m"( *p), "=r"(x), "=&m"(p[1]) :: "memory");
    asm volatile("nop" : "=r"(global), "=r"(s));
    asm volatile("nop" : "=r"(p[x]) : "r"(&p) : "cc");
    asm volatile("nop" : "=r"(x) :: "cc", "memory");
    asm volatile("nop" ::: "memory");
    register long v asm("r10");
    asm volatile("nop" : "=r"(x), "=r"(v), "=r"(p));
  }
  void outputs_bad(long *p, long x, long &r, T t) {
    asm volatile("nop" : "+&r"(p), "=&r"( *p));
    asm volatile("nop" : "+m"(p), "=&r"(p[1]));
    asm volatile("nop" : "=&r"(p[1]) : "r"(&p) : "cc", "memory");
    asm volatile("nop" : "=r"(x), "=r"(r));
    asm volatile("nop" : "=r"(x), "=rm"( *p));
    asm volatile("nop" : [m] "=r"(x), [n] "=r"(p[1]));
    asm volatile("nop" : "=r"(x), "=r"(t.x));
    asm volatile("nop" : "=r,r"(x), "=m,r"( *p));
  }
  void outputs_binding(T *q) {
    auto &[x, y] = *q;
    asm volatile("nop" : "+&r"(q), "=&r"(x));
    asm volatile("nop" : "=m"(x) : "r"(y));
  }
  void T::outputs_this(T *q) { asm volatile("nop" : "+&r"(q), "=&r"(x)); }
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

(** A block without outputs is volatile. *)
Goal asm_volatile false [] = true. Proof. done. Qed.
Goal forall o outs, asm_volatile false (o :: outs) = false. Proof. done. Qed.

(** [asm_operands_pure] for the blocks at the top level of a function. *)
Definition operands_pure (f : name) : list bool :=
  match source.(symbols) !! f with
  | Some (Ofunction {| f_body := Some (Impl (Sseq ss)) |}) =>
      omap (fun s => if s is Sasm _ _ ins outs _ then Some (asm_operands_pure outs ins) else None) ss
  | _ => []
  end.
Goal operands_pure "operands(int)" = [true; true; true; true; true].
Proof. by vm_compute. Qed.
Goal operands_pure "pure(int*, int)" = [true; true; true]. Proof. by vm_compute. Qed.
Goal operands_pure "read_write_call(int)" = [false]. Proof. by vm_compute. Qed.
Goal operands_pure "two_effects(int)" = [false]. Proof. by vm_compute. Qed.
Goal operands_pure "immediate(int)" = [false]. Proof. by vm_compute. Qed.
Goal operands_pure "vla(int)" = [false; false; false]. Proof. by vm_compute. Qed.

(** The outputs of the last block of [outputs_binding]. *)
Goal match source.(symbols) !! "outputs_binding(T*)"%cpp_name with
     | Some (Ofunction {| f_body := Some (Impl (Sseq [_; _; Sasm _ _ ins outs _])) |}) =>
         outs = [("=m", Ederef (Eaddrof (Evar "x" Tlong)) Tlong)] /\
         ins = [("r", Ecast Cl2r (Evar "y" Tlong))]
     | _ => False
     end.
Proof. by vm_compute. Qed.

Goal List.map asm_memory_only
       ["=m"; "+m"; "=&m"; "[a] =m"; "[a] {r10} =m"; "m"] = repeat true 6.
Proof. by vm_compute. Qed.
Goal List.map asm_memory_only
       [""; "=r"; "=rm"; "=g"; "=m,r"; "[m] =r"; "[m] {m} =r"; "=r# m"; "[a] =r# m"; "=Q"; "[m]"; "0"] =
     repeat false 12.
Proof. by vm_compute. Qed.

(** [asm_outputs_stable] for the blocks at the top level of a function. *)
Definition outputs_stable (f : name) : list bool :=
  match source.(symbols) !! f with
  | Some (Ofunction {| f_body := Some (Impl (Sseq ss)) |})
  | Some (Omethod {| m_body := Some (UserDefined (Sseq ss)) |}) =>
      omap (fun s =>
        if s is Sasm _ _ _ outs clobbers then Some (asm_outputs_stable outs clobbers) else None) ss
  | _ => []
  end.
Goal outputs_stable "operands(int)" = [true; true; true; true; true].
Proof. by vm_compute. Qed.
Goal outputs_stable "outputs_ok(long*, long, unsigned long)" = repeat true 8.
Proof. by vm_compute. Qed.
Goal outputs_stable "outputs_bad(long*, long, long&, T)" = repeat false 8.
Proof. by vm_compute. Qed.
Goal outputs_stable "outputs_binding(T*)" = [false; true]. Proof. by vm_compute. Qed.
Goal outputs_stable "T::outputs_this(T*)" = [false]. Proof. by vm_compute. Qed.

(** What the support report says. *)
Eval vm_compute in
  List.map (fun e => (report.input e, report.status e, report.unsupported e, report.partial e))
    (report.run source
      ["operands(int)"; "no_outputs(int)"; "not_volatile(int)"; "not_volatile_mem(int&, const int&)";
       "not_volatile_class(C&)"; "jumps()";
       "bitfield_in(BF&)"; "bitfield_out(BF&)"; "cast_out(int)"; "cast_in(int)";
       "class_glvalue(C&)"; "class_prvalue()"; "read_write_call(int)"; "pure(int*, int)";
       "outputs_ok(long*, long, unsigned long)"; "outputs_bad(long*, long, long&, T)"]).
