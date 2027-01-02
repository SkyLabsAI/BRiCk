(*
 * Copyright (c) 2020-2026 BlueRock Security, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)

Require Export elpi.apps.NES.NES.
Require Import stdpp.fin_maps.
Require Import skylabs.prelude.base.
Require Import skylabs.prelude.avl.
Require Import skylabs.prelude.lens.
Require Import skylabs.prelude.elpi.derive.
Require Import skylabs.prelude.elpi.derive.lens.
Require Import skylabs.prelude.pstring.
Require Import skylabs.lang.cpp.syntax.core.
Require Import skylabs.lang.cpp.syntax.types.
Require Import skylabs.lang.cpp.syntax.decl.
Require Import skylabs.lang.cpp.syntax.namemap.

(** The record [abi.t] is in [preliminary.v]. Here are the definitions that
need [type].

TODO: maybe just ABI because we're in the context of C++.
*)
NES.Begin abi.
  Definition uintptr_t_type (info : t) : type :=
    Tnum info.(uintptr_t_rank) Unsigned.
  Definition size_t_type (info : t) : type :=
    Tnum info.(size_t_rank) Unsigned.
  Definition ptrdiff_t_type (info : t) : type :=
    Tnum info.(ptrdiff_t_rank) Signed.
  Definition pointer_size_bitsize (info : t) : bitsize :=
    int_rank.bitsize info info.(uintptr_t_rank).

  (** [is_member_function ty] tells if the class member type [ty] is a function
      type. It is [None] if [ty] does not tell, because it is dependent, for
      example <<T>> or <<typename T::type>>.

      This function relies on two properties of the types that <<cpp2v>> prints
      for code that is not a template:
      - A name names a class or an enum. For an alias of a function type,
        <<cpp2v>> prints the function type.
      - An unsupported member type is not a function type. If <<cpp2v>> cannot
        print the type of a member function, the type of the pointer to it and
        the expression <<&C::f>> are unsupported as a whole.

      In a template, <<cpp2v>> can print a dependent type such that BRiCk does
      not see that it is dependent, for example as [Tunsupported]. Then the
      result can be wrong. The logic has no rules for templates. *)
  Fixpoint is_member_function (ty : type) : option bool :=
    match ty with
    | Tfunction _ =>
        Some true
    | Tqualified _ ty | Trealigned _ ty | Tattributed _ ty =>
        is_member_function ty
    | Tnamed nm | Tenum nm =>
        if is_dependentN nm then None else Some false
    | Tptr _ | Tref _ | Trv_ref _
    | Tnum _ _ | Tchar_ _ | Tvoid | Tbool | Tfloat_ _ | Tnullptr | Tarch _ _
    | Tarray _ _ | Tincomplete_array _ | Tvariable_array _ _
    | Tmember_pointer _ _ | Tunsupported _ =>
        Some false
    | Tdecltype _ | Texprtype _
    | Tparam _ | Tpack_expansion _ | Tresult_param _ | Tresult_global _
    | Tresult_unop _ _ | Tresult_binop _ _ _
    | Tresult_call _ _ | Tresult_member_call _ _ _
    | Tresult_parenlist _ _ | Tresult_member _ _
    | Tauto =>
        None
    end.

  (** [member_pointer_bitsize info ty] is the size of the type [ty C::*], a
      pointer to a member of type [ty] of some class [C]. The Itanium C++ ABI
      (<https://itanium-cxx-abi.github.io/cxx-abi/abi.html#member-pointers>)
      represents a pointer to a data member by one [ptrdiff_t], and a pointer
      to a member function by a function pointer and a [ptrdiff_t]. As Clang
      does, we compute the size of this pair as two times the size of
      [ptrdiff_t]. The size does not depend on [C], and [C] can be incomplete.

      <<cpp2v>> refuses targets with a different C++ ABI. In the Microsoft ABI,
      the size depends on the inheritance of [C].

      The result is [None] if [ty] does not tell if the member is a function
      ([is_member_function]). *)
  Definition member_pointer_bitsize (info : t) (ty : type) : option bitsize :=
    let word := int_rank.bitsize info info.(ptrdiff_t_rank) in
    match is_member_function ty with
    | Some true =>
        match word with
        | bitsize.W8 => Some bitsize.W16
        | bitsize.W16 => Some bitsize.W32
        | bitsize.W32 => Some bitsize.W64
        | bitsize.W64 => Some bitsize.W128
        | bitsize.W128 => None (* no target has such a [ptrdiff_t] *)
        end
    | Some false => Some word
    | None => None
    end.

  Lemma is_member_function_erase_qualifiers ty :
    is_member_function (erase_qualifiers ty) = is_member_function ty.
  Proof. by induction ty. Qed.
  Lemma member_pointer_bitsize_erase_qualifiers info ty :
    member_pointer_bitsize info (erase_qualifiers ty) = member_pointer_bitsize info ty.
  Proof. by rewrite /member_pointer_bitsize is_member_function_erase_qualifiers. Qed.

  Definition signedness_of_char (info : t) (ct : char_type) : signed :=
    match ct with
    | char_type.Cchar => info.(char_signed)
    | char_type.Cwchar => info.(wchar_signed)
    | _ => Unsigned
    end.

  (** [equivalent_int_type info ct] is the integral type that is equivalent
      (in rank and signedness) to [ct].
   *)
  #[local] Definition find_equiv (info : t) (ct : char_type)
    (res := find (fun a => bool_decide (char_type.bitsN ct <= int_rank.bitsN info a)%N) int_rank.ranks)
    : match res with
      | None => unit
      | Some _ => int_rank.t
      end :=
    match res as X return match X with
                          | None => unit
                          | Some _ => int_rank.t
                          end with
    | None => tt
    | Some x => x
    end.

  Definition equivalent_int_type (info : t) (ct : char_type) : integral_type.t :=
    let bits :=
      (* NOTE the setup here computes the appropriate type given the size
         constraints defined in [char_type.bitsN] and [int_type.bitsN] *)
      match ct with
      | char_type.Cchar => int_rank.Ichar
      | char_type.C8 => Evaluate (find_equiv info char_type.C8)
      | char_type.C16 => Evaluate (find_equiv info char_type.C16)
      | char_type.C32 => Evaluate (find_equiv info char_type.C32)
      | char_type.Cwchar => Evaluate (find_equiv info char_type.Cwchar)
      end
    in
    integral_type.mk bits (signedness_of_char info ct).

  (** Common Linux ABIs. Just for testing. *)

  Definition x64_linux : t :=
    mkT Long64 int_rank.Ilong int_rank.Ilong int_rank.Ilong
      Signed Signed Little lang_version.Cpp17 true true 16 true true 16.
  Definition armle64_linux : t :=
    mkT Long64 int_rank.Ilong int_rank.Ilong int_rank.Ilong
      Unsigned Unsigned Little lang_version.Cpp17 true true 16 true true 16.
  Definition arm32_linux : t :=
    mkT Long32 int_rank.Iint int_rank.Iint int_rank.Iint
      Unsigned Unsigned Little lang_version.Cpp17 true true 8 true true 8.

  Definition abi_default : t := x64_linux.
NES.End abi.
