Require Import skylabs.lang.cpp.syntax.
Require Import Stdlib.NArith.BinNat.
#[local] Open Scope N_scope.

Require test.x64.
Require test.aarch64.

Goal x64.source.(abi) =
  abi.mkT abi.Long64 int_rank.Ilong int_rank.Ilong int_rank.Ilong
    Signed Signed Little lang_version.Cpp17 true true 16 true true 16 abi.Fp_contract true.
Proof. vm_compute; reflexivity. Qed.

Goal aarch64.source.(abi) =
  abi.mkT abi.Long64 int_rank.Ilong int_rank.Ilong int_rank.Ilong
    Unsigned Unsigned Little lang_version.Cpp17 true true 16 true true 16 abi.Fp_contract true.
Proof. vm_compute; reflexivity. Qed.
