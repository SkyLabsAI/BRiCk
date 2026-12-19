(*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)

(** * Assembly / C++ interoperability axiom

    Parallel to [compile.v] (which connects C++ function definitions via
    [code_at] / [wp_func] to [wp_fptr]), this module provides a minimal,
    architecture-independent axiomatic boundary connecting externally verified
    [extern "C"] assembly routines to BRiCk's [wp_fptr] and [cptrR].

    Motivating use case:
    - Hand-written x86-64 assembly routines invoked from C++ via C ABI function
      pointers, such as Monad's 256-bit multiplication [monad_vm_runtime_mul] in
      <https://github.com/category-labs/monad/blob/c9473deea5b14073e75599948f55f0841922bb2b/category/vm/runtime/math.S#L18-L66>,
      declared in
      <https://github.com/category-labs/monad/blob/c9473deea5b14073e75599948f55f0841922bb2b/category/vm/runtime/math/intrinsics.hpp#L23-L40>,
      and invoked in-place as [mul(bp, ap, bp)] from the EVM interpreter in
      <https://github.com/category-labs/monad/blob/c9473deea5b14073e75599948f55f0841922bb2b/category/vm/interpreter/instruction_table.hpp#L420-L435>
      via
      <https://github.com/category-labs/monad/blob/c9473deea5b14073e75599948f55f0841922bb2b/category/vm/interpreter/call_runtime.hpp#L29-L65>.

    Design principles:
    1. Zero external ISA dependencies in BRiCk: the contract [AsmByteContract]
       is stated purely in terms of C-ABI scalar/pointer argument values and
       flat unsigned byte slices ([list N] with each byte [< 256]), connected
       to C++ memory via BRiCk's existing [rawsR] / [raw_int_byte] object
       representation.
    2. Explicit aliasing support: pointer arguments are passed as [AsmValPtr p]
       and related to read-only ([ro_slices]) and mutable ([rw_slices]) byte
       slices by [asm_c_pre], directly supporting in-place calls such as
       [f(bp, ap, bp)] where two pointer parameters alias the same mutable
       buffer.
    3. External verification obligation: [asm_code_at c p] asserts that loaded
       machine code at [p] satisfies [c] under the target C ABI (preserving
       callee-saved registers and stack pointer, accessing no memory outside
       the union of [ro_slices], [rw_slices], and its own stack frame, and
       terminating with updated bytes and return value satisfying [asm_c_post]).
       This obligation can be discharged in any external ISA semantics (e.g.,
       Jasmin x86-64 + Iris adequacy). *)

Require Import skylabs.prelude.base.
Require Import skylabs.iris.extra.proofmode.proofmode.
Require Import skylabs.lang.cpp.syntax.
Require Import skylabs.lang.cpp.semantics.
Require Import skylabs.lang.cpp.logic.

(** ** Pure C-ABI byte-buffer contracts *)

(** A by-value C-ABI argument passed across the C++ / assembly boundary. *)
Inductive asm_arg_val : Type :=
| AsmValPtr (p : ptr)
| AsmValInt (z : Z).

Definition asm_arg_val_to_val (v : asm_arg_val) : val :=
  match v with
  | AsmValPtr p => Vptr p
  | AsmValInt z => Vint z
  end.

(** A by-value C-ABI return value from an external assembly function. *)
Inductive asm_ret_val : Type :=
| AsmRetVoid
| AsmRetInt (z : Z).

Definition asm_ret_val_to_val (rv : asm_ret_val) : val :=
  match rv with
  | AsmRetVoid => Vvoid
  | AsmRetInt z => Vint z
  end.

(** A flat byte buffer [(base_ptr, byte_values)] viewed by assembly. *)
Definition asm_byte_slice : Type := ptr * list N.

Definition asm_bytes_wf (bs : list N) : Prop :=
  List.Forall (fun b => (b < 256)%N) bs.

Definition asm_slice_updated (before after : asm_byte_slice) : Prop :=
  before.1 = after.1 /\
  length before.2 = length after.2 /\
  asm_bytes_wf after.2.

(** Parameter and return type compatibility at the C-ABI boundary. *)
Definition asm_arg_type_matches {σ : genv} (ty : type) (v : asm_arg_val) : Prop :=
  match drop_qualifiers ty, v with
  | Tptr _, AsmValPtr _ => True
  | Tnum sz sgn, AsmValInt z => has_type_prop (Vint z) (Tnum sz sgn)
  | _, _ => False
  end.

Definition asm_ret_type_matches {σ : genv} (ty : type) (rv : asm_ret_val) : Prop :=
  match drop_qualifiers ty, rv with
  | Tvoid, AsmRetVoid => True
  | Tnum sz sgn, AsmRetInt z => has_type_prop (Vint z) (Tnum sz sgn)
  | _, _ => False
  end.

(** A pure, architecture-independent C-ABI byte-buffer contract for an external
    [extern "C"] assembly routine. *)
Record AsmByteContract : Type := {
  asm_c_args : list type;
  asm_c_ret  : type;
  asm_c_pre  : list asm_arg_val -> list asm_byte_slice -> list asm_byte_slice -> Prop;
  asm_c_post : list asm_arg_val -> list asm_byte_slice -> list asm_byte_slice ->
               list asm_byte_slice -> asm_ret_val -> Prop;
}.

Definition asm_contract_type (c : AsmByteContract) : type :=
  normalize_type (Tfunction {|
    ft_cc := CC_C;
    ft_arity := Ar_Definite;
    ft_return := c.(asm_c_ret);
    ft_params := c.(asm_c_args);
  |}).

(** ** Representation helpers and assembly-interop axiom *)

Section with_Σ.
  Context `{Σ : cpp_logic} {σ : genv}.

  (** Ownership of a flat byte slice in BRiCk's C++ abstract memory ([rawsR]). *)
  Definition asm_sliceR (q : cQp.t) (sl : asm_byte_slice) : mpred :=
    sl.1 |-> rawsR q (raw_int_byte <$> sl.2).

  (** Ownership of the caller-materialized parameter storage locations passed
      to [wp_fptr]. *)
  Definition asm_arg_slotsR (ls : list ptr) (tys : list type) (args : list asm_arg_val) : mpred :=
    [∗ list] x ∈ (zip ls (zip tys args) : list (ptr * (type * asm_arg_val))),
      let '(pv, (ty, v)) := x in
      _at pv (tptsto_fuzzyR (to_heap_type ty)
               (if q_const (types.decompose_type ty).1 then cQp.c 1 else cQp.m 1)
               (asm_arg_val_to_val v)).

  Definition asm_arg_slots_anyR (ls : list ptr) (tys : list type) : mpred :=
    [∗ list] x ∈ (zip ls tys : list (ptr * type)),
      let '(pv, ty) := x in
      _at pv (anyR (to_heap_type ty)
               (if q_const (types.decompose_type ty).1 then cQp.c 1 else cQp.m 1)).

  Definition asm_ret_slotR (ret_ty : type) (rv : asm_ret_val) (pr : ptr) : mpred :=
    pr |-> primR (to_heap_type ret_ty)
             (if q_const (types.decompose_type ret_ty).1 then cQp.c 1 else cQp.m 1)
             (asm_ret_val_to_val rv).

  (** [asm_code_at c p] asserts that function pointer [p] points to loaded
      external assembly code satisfying the C-ABI byte-buffer contract [c].

      This is the assembly counterpart to [code_at tu f p] in [logic/pred.v]. *)
  Parameter asm_code_at : AsmByteContract -> ptr -> mpred.

  #[global] Declare Instance asm_code_at_persistent c p : Persistent (asm_code_at c p).
  #[global] Declare Instance asm_code_at_affine c p : Affine (asm_code_at c p).
  #[global] Declare Instance asm_code_at_timeless c p : Timeless (asm_code_at c p).

  Axiom asm_code_at_live : forall c p,
    asm_code_at c p |-- live_ptr p.

  Axiom asm_code_at_strict_valid : forall c p,
    asm_code_at c p |-- strict_valid_ptr p.

  (** Soundness axiom for calling externally verified [extern "C"] assembly
      from C++ (parallel to [compile.code_at_ok]).

      Calling [p] with materialized parameter storage [ls] holding values [args],
      read-only byte slices [ro_qs] (at arbitrary fractional permissions), and
      exclusively owned mutable byte slices [rw_slices] satisfying [c.(asm_c_pre)]
      updates [rw_slices] in place to some [rw_slices'] and returns [rv]
      satisfying [c.(asm_c_post)], leaving all read-only slices and all framed
      C++ state untouched. *)
  Axiom asm_code_at_ok : forall (c : AsmByteContract) (p : ptr)
      (ls : list ptr) (args : list asm_arg_val)
      (ro_qs : list (cQp.t * asm_byte_slice))
      (rw_slices : list asm_byte_slice)
      (Q : ptr -> epred),
    asm_code_at c p **
    [| Forall2 asm_arg_type_matches c.(asm_c_args) args |] **
    [| length ls = length c.(asm_c_args) |] **
    [| List.Forall (fun sl => asm_bytes_wf sl.2) (snd <$> ro_qs) |] **
    [| List.Forall (fun sl => asm_bytes_wf sl.2) rw_slices |] **
    [| c.(asm_c_pre) args (snd <$> ro_qs) rw_slices |] **
    asm_arg_slotsR ls c.(asm_c_args) args **
    ([∗ list] qsl ∈ ro_qs, asm_sliceR qsl.1 qsl.2) **
    ([∗ list] sl ∈ rw_slices, asm_sliceR 1$m sl) **
    (Forall (rw_slices' : list asm_byte_slice) (rv : asm_ret_val) (pr : ptr),
       [| asm_ret_type_matches c.(asm_c_ret) rv |] -*
       [| Forall2 asm_slice_updated rw_slices rw_slices' |] -*
       [| c.(asm_c_post) args (snd <$> ro_qs) rw_slices rw_slices' rv |] -*
       asm_arg_slots_anyR ls c.(asm_c_args) -*
       ([∗ list] qsl ∈ ro_qs, asm_sliceR qsl.1 qsl.2) -*
       ([∗ list] sl' ∈ rw_slices', asm_sliceR 1$m sl') -*
       asm_ret_slotR c.(asm_c_ret) rv pr -*
       Q pr)
    |-- wp_fptr (asm_contract_type c) p ls Q.

  (** Derived lifting lemma: any [function_spec] whose calling convention and
      signature match [c] and whose precondition establishes [c]'s byte-level
      precondition and postcondition continuation is satisfied by
      [asm_code_at c p]. *)
  Lemma asm_code_at_cptrR (c : AsmByteContract) (fs : function_spec) (p : ptr) :
    type_of_spec fs = asm_contract_type c ->
    (□ Forall (ls : list ptr) (Q : ptr -> epred),
      fs.(fs_spec) ls Q -*
      Exists (args : list asm_arg_val)
             (ro_qs : list (cQp.t * asm_byte_slice))
             (rw_slices : list asm_byte_slice),
        [| Forall2 asm_arg_type_matches c.(asm_c_args) args |] **
        [| length ls = length c.(asm_c_args) |] **
        [| List.Forall (fun sl => asm_bytes_wf sl.2) (snd <$> ro_qs) |] **
        [| List.Forall (fun sl => asm_bytes_wf sl.2) rw_slices |] **
        [| c.(asm_c_pre) args (snd <$> ro_qs) rw_slices |] **
        asm_arg_slotsR ls c.(asm_c_args) args **
        ([∗ list] qsl ∈ ro_qs, asm_sliceR qsl.1 qsl.2) **
        ([∗ list] sl ∈ rw_slices, asm_sliceR 1$m sl) **
        (Forall (rw_slices' : list asm_byte_slice) (rv : asm_ret_val) (pr : ptr),
           [| asm_ret_type_matches c.(asm_c_ret) rv |] -*
           [| Forall2 asm_slice_updated rw_slices rw_slices' |] -*
           [| c.(asm_c_post) args (snd <$> ro_qs) rw_slices rw_slices' rv |] -*
           asm_arg_slots_anyR ls c.(asm_c_args) -*
           ([∗ list] qsl ∈ ro_qs, asm_sliceR qsl.1 qsl.2) -*
           ([∗ list] sl' ∈ rw_slices', asm_sliceR 1$m sl') -*
           asm_ret_slotR c.(asm_c_ret) rv pr -*
           Q pr))
    |-- asm_code_at c p -* p |-> cptrR fs.
  Proof.
    intros Hty.
    rewrite cptrR_eq /cptrR_def _at_as_Rep Hty.
    iIntros "#Hlift #Hasm".
    iSplit.
    - iApply (asm_code_at_strict_valid with "Hasm").
    - iModIntro. iIntros (ls Q) "Hpre".
      iDestruct ("Hlift" with "Hpre") as (args ro_qs rw_slices)
        "(%Hargs & %Hlen & %Hro_wf & %Hrw_wf & %Hcpre & Hslots & Hro & Hrw & HK)".
      iApply (asm_code_at_ok c p ls args ro_qs rw_slices Q).
      iFrame "#∗%".
  Qed.

End with_Σ.
