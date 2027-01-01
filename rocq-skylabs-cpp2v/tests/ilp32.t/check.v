Require Import skylabs.lang.cpp.cpp.

Require test.arm.
Require test.x64.

Goal arm.source.(abi) =
  abi.mkT abi.Long32 int_rank.Iint int_rank.Iint int_rank.Iint
    Unsigned Unsigned Little lang_version.Cpp17 true true 8 true true 8 abi.Fp_contract true.
Proof. vm_compute; reflexivity. Qed.

Goal int_rank.bytesN arm.source.(abi) int_rank.Ilong = 4%N.
Proof. vm_compute; reflexivity. Qed.

Goal int_rank.bytesN x64.source.(abi) int_rank.Ilong = 8%N.
Proof. vm_compute; reflexivity. Qed.

(** The sizes hold in each [genv] that contains the translation unit. *)
Section with_genv.
  Context {σ : genv} (Hσ : arm.source ⊧ σ).

  (** [long] and pointers have 4 bytes. *)
  Goal size_of σ Tlong = Some 4%N /\ size_of σ Tulong = Some 4%N /\
       size_of σ (Tptr Tint) = Some 4%N.
  Proof using Hσ.
    cbn -[genv_abi]. unfold pointer_size, pointer_size_bitsize. rw !(genv_abi_tu _ _ Hσ).
    vm_compute; repeat split; reflexivity.
  Qed.

  (** [S] has 16 bytes, as in the layout that Clang computes. *)
  Goal size_of σ (Tnamed (Nglobal (Nid "S"))) = Some 16%N.
  Proof using Hσ. by erewrite size_of_genv_compat; [|done|vm_compute; reflexivity]. Qed.

  (** [P] has [char] and a packed [long]. *)
  Goal size_of σ (Tnamed (Nglobal (Nid "P"))) = Some 5%N.
  Proof using Hσ. by erewrite size_of_genv_compat; [|done|vm_compute; reflexivity]. Qed.
End with_genv.
