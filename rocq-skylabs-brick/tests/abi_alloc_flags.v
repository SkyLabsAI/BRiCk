(*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)
(** Test: the ABI record contains the flags that change the selection of the
    allocation and deallocation functions.

    With <<-fsized-deallocation>>, the virtual destructor of [B] selects the
    sized global <<operator delete>>; without it, the unsized one. Two translation units compiled with different
    flags must not link: [sub_module] requires equal ABI records, so the
    difference is an ABI mismatch. *)
Require Import skylabs.lang.cpp.parser.
Require Import skylabs.lang.cpp.parser.plugin.cpp2v.
Require Import skylabs.lang.cpp.semantics.

cpp.prog sized flags "-std=c++23 --target=x86_64-linux-gnu -fsized-deallocation" prog cpp:{{
struct B { virtual ~B(); };
B::~B() {}
}}.

cpp.prog unsized flags "-std=c++23 --target=x86_64-linux-gnu -fno-sized-deallocation" prog cpp:{{
struct B { virtual ~B(); };
B::~B() {}
}}.

cpp.prog overaligned flags "-std=c++23 --target=x86_64-linux-gnu -fno-aligned-allocation -fnew-alignment=8" prog cpp:{{
struct B { virtual ~B(); };
}}.

Example sized_abi :
  sized.(abi) = abi.mkT abi.Long64 int_rank.Ilong int_rank.Ilong int_rank.Ilong Signed Signed Little lang_version.Cpp23 true true 16 true true 16 abi.Fp_contract true.
Proof. vm_compute. reflexivity. Qed.

Example unsized_abi :
  unsized.(abi) = abi.mkT abi.Long64 int_rank.Ilong int_rank.Ilong int_rank.Ilong Signed Signed Little lang_version.Cpp23 false true 16 true true 16 abi.Fp_contract true.
Proof. vm_compute. reflexivity. Qed.

Example overaligned_abi :
  overaligned.(abi) = abi.mkT abi.Long64 int_rank.Ilong int_rank.Ilong int_rank.Ilong Signed Signed Little lang_version.Cpp23 true false 8 true true 16 abi.Fp_contract true.
Proof. vm_compute. reflexivity. Qed.

(** The two units select different functions for [B]... *)
#[local] Definition delete_of (tu : translation_unit) : option (option obj_name) :=
  match tu.(types) !! "B"%cpp_name with
  | Some (Gstruct s) => Some s.(s_delete)
  | _ => None
  end.

Example delete_differs :
  (delete_of sized, delete_of unsized) =
  (Some (Some "operator delete(void*, unsigned long)"%cpp_name),
   Some (Some "operator delete(void*)"%cpp_name)).
Proof. vm_compute. reflexivity. Qed.

(** ... and [sub_module] reports the ABI mismatch, in each direction. *)
Example abi_mismatch :
  (sub_module_mismatch.compute unsized sized).(sub_module_mismatch.abi_mismatch) = true /\
  (sub_module_mismatch.compute sized unsized).(sub_module_mismatch.abi_mismatch) = true.
Proof. vm_compute. split; reflexivity. Qed.
