(*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)
(** The sizes of pointers to members, which come from [ptrdiff_t] of the ABI.
    The test <<member_pointer_size.t>> of cpp2v compares them with the layouts of
    Clang. *)
Require Import skylabs.prelude.base.
Require Import skylabs.lang.cpp.syntax.
Require Import skylabs.lang.cpp.semantics.genv.
Require Import skylabs.lang.cpp.semantics.types.

#[local] Definition data_type : type := "int C::*"%cpp_type.
#[local] Definition function_type : type := "void (C::*)()"%cpp_type.

#[local] Definition env (info : abi.t) : genv := {| genv_tu := empty_tu info |}.

(** A pointer to a data member has one word, and a pointer to a member
    function has two. *)
Example data_and_function_sizes :
  map (size_of (env abi.x64_linux)) [data_type; function_type] = [Some 8; Some 16]%N /\
  map (size_of (env abi.arm32_linux)) [data_type; function_type] = [Some 4; Some 8]%N.
Proof. split; reflexivity. Qed.

(** The word is [ptrdiff_t], not the pointer or [long]. *)
#[local] Definition mixed_abi : abi.t :=
  abi.mkT abi.Long64 int_rank.Ilong int_rank.Ilong int_rank.Iint
    Signed Signed Little lang_version.Cpp17 true true 16 true true 16.
Example word_is_ptrdiff_t :
  pointer_size (env mixed_abi) = 8%N /\
  map (size_of (env mixed_abi)) [data_type; function_type] = [Some 4; Some 8]%N.
Proof. split; reflexivity. Qed.

(** Qualifiers, stated alignments and attributes of the member do not change the
    size. A pointer to a pointer to a member function points to a data member.
    An unsupported member type is not a function type: see
    [abi.is_member_function]. *)
Example wrapped_member_types :
  map (fun ty => size_of (env abi.x64_linux) (Tmember_pointer (Tnamed "C") ty))
    [Tconst Tint; Trealigned 32 Tint; Tarray Tint 3; Tnamed "D"; data_type; function_type;
     Tattributed [] Tint; Tunsupported "type";
     Tconst (Tfunction (FunctionType Tvoid []));
     Tattributed [] (Tfunction (FunctionType Tvoid []));
     Tfunction (FunctionType (Tparam "T") [Tparam "U"])] =
    [Some 8; Some 8; Some 8; Some 8; Some 8; Some 8; Some 8; Some 8;
     Some 16; Some 16; Some 16]%N.
Proof. reflexivity. Qed.

(** The size is not known if the member type is dependent and can be a function
    type: <<T C::*>> and <<typename T::type C::*>> are pointers to member
    functions if [T] or <<T::type>> is a function type. *)
Example dependent_member_types :
  map (fun ty => size_of (env abi.x64_linux) (Tmember_pointer (Tnamed "C") ty))
    [Tparam "T"; Tconst (Tparam "T");
     Tnamed (Nscoped (Ndependent (Tparam "T")) (Nid "type"));
     Tdecltype (Eparam "x"); Tauto; Tattributed [] (Tparam "T")] =
  repeat None 6.
Proof. reflexivity. Qed.

(** The class does not change the size. *)
Example dependent_class :
  map (size_of (env abi.x64_linux))
    [Tmember_pointer (Tparam "T") Tint;
     Tmember_pointer (Tparam "T") (Tfunction (FunctionType Tvoid []))] =
  [Some 8; Some 16]%N.
Proof. reflexivity. Qed.

Example qualified_member_pointer_array :
  map (fun ty => size_of (env abi.x64_linux) (Tarray (Tconst ty) 3)) [data_type; function_type] =
  [Some 24; Some 48]%N.
Proof. reflexivity. Qed.

(** A [genv] cannot change the sizes of a translation unit. *)
Section with_genv.
  Context {σ : genv} {tu : translation_unit} (Habi : tu.(abi) = abi.x64_linux) {MOD : tu ⊧ σ}.

  Example sizes_in_extension :
    size_of σ data_type = Some 8%N /\ size_of σ function_type = Some 16%N.
  Proof using Habi MOD. by rewrite !size_of_member_pointer Habi. Qed.

  Example sizes_differ : size_of σ data_type <> size_of σ function_type.
  Proof using Habi MOD. by rewrite !size_of_member_pointer Habi. Qed.
End with_genv.

Section with_concrete_unit.
  Context {σ : genv} {MOD : (empty_tu abi.x64_linux) ⊧ σ}.

  Example data_size_instance : SizeOf data_type 8.
  Proof using MOD. apply _. Qed.
  Example function_size_instance : SizeOf function_type 16.
  Proof using MOD. apply _. Qed.
  Example has_size_instances : HasSize data_type /\ HasSize function_type.
  Proof using MOD. split; apply _. Qed.

  Example member_pointer_alignment :
    is_Some (align_of data_type) /\ is_Some (align_of function_type).
  Proof using MOD.
    split; [destruct (align_of_size_of_some data_type 8) as [al [Hal _]]
           |destruct (align_of_size_of_some function_type 16) as [al [Hal _]]];
      by [apply size_of_spec|exists al].
  Qed.
End with_concrete_unit.
