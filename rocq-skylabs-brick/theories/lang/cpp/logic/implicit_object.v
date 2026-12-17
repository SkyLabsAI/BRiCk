(*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)

(** * Implicit object creation (P0593R6)

    Written by Claude. This file is a prototype.

    Some operations implicitly create objects in a region of storage
    (<https://eel.is/c++draft/intro.object#13>). The operations are
    (<https://eel.is/c++draft/intro.object#16>,
    <https://eel.is/c++draft/c.malloc#4>,
    <https://eel.is/c++draft/cstring.syn#3>):

    - <<malloc>>, <<calloc>>, <<aligned_alloc>> and <<realloc>>,
    - a function with the name <<operator new>> or <<operator new[]>>,
    - <<memcpy>> and <<memmove>>, in the destination,
    - an operation that starts the lifetime of an array of
      <<unsigned char>> or <<std::byte>>.

    The created objects have implicit-lifetime types. The abstract machine
    selects the set of objects that gives the program defined behavior.

    ** The rule

    BRiCk has no ghost rule for implicit object creation. The specification
    of each creating operation gives the created object to the caller:

    - The caller selects the type [ty] when the caller calls the operation.
      This is the angelic selection of the standard. A proof is not a program
      execution, thus the proof can select the type before the program uses
      the object.
    - [ty] must satisfy [implicit_lifetime_type].
    - The postcondition gives [p |-> anyR ty 1$m] where a specification
      without object creation gives [p |-> blockR sz 1$m]. Thus the caller
      also gets [type_ptr ty p].
    - <<malloc>> returns the pointer [p] to the created object. This pointer
      is new for each call, because the allocation is new.
    - <<memcpy>> and <<memmove>> return "a pointer to a suitable created
      object". The specification gives a new pointer [p'] and
      [provides_storage p p' ty], as [wp_operand_new] does for a
      new-expression. The destination pointer [p] does not get the new type.

    ** Why there is no ghost rule

    A ghost rule [p |-> tblockR ty 1$m |-- |={E}=> p |-> anyR ty 1$m] at
    the same pointer is not sound. [implicit_destruct_int] is its inverse.
    With the two rules, a proof can give two unrelated types to one pointer
    [p] without a program operation. Then [type_ptr ty1 p] and
    [type_ptr ty2 p] are true together, and [primR_to_rawsR] reads the bytes
    of an object of type [ty2] as a value of type [ty1]. The C++ standard
    makes this read undefined (<https://eel.is/c++draft/basic.lval#11>), and
    GCC and Clang use this fact to optimize (type-based alias analysis).
    See <<tests/unsound/conditional/same_ptr_retyping>> in auto for a
    program that such a proof gets wrong.

    The raw-byte rules [primR_to_rawsR] and [decode_int_anyR] are sound only
    while this invariant holds: the types [ty] for which [type_ptr ty p] is
    true at one pointer [p] are related. The related types are the type of
    the object, the arrays of which the object is the first element,
    [Tbyte] for the object representation, and [Trealigned] forms. Each rule
    that gives a new type to storage must give a new pointer, or must be
    applied one time only for each allocation.

    See also <<theories/noimport/doc/cpp/implicit_object_creation.md>>. *)

Require Import skylabs.prelude.base.
Require Import skylabs.lang.cpp.syntax.
Require Import skylabs.lang.cpp.semantics.

(** [implicit_lifetime_type tu ty] is a decidable sufficient condition for
    "[ty] is an implicit-lifetime type"
    (<https://eel.is/c++draft/basic.types.general#8>): "Scalar types,
    implicit-lifetime class types, array types, and cv-qualified versions of
    these types".

    The condition accepts fewer types than the standard:

    - An array type is accepted only if its element type is accepted. The
      standard accepts each array type, but then implicit creation starts the
      lifetime of the array only, not the lifetime of its elements. The
      specifications give [anyR], which owns the elements.
    - A class is accepted only if cpp2v marks it [POD] and trivially
      destructible. Clang's <<isPOD>> implies that the class is an aggregate,
      that its destructor is not user-provided, and that it has no reference
      members. Such a class is an implicit-lifetime class
      (<https://eel.is/c++draft/class.prop#8>). The members of a [POD] class
      are [POD] types, thus the function does not examine the members.
    - Unions are not accepted. An object of union type needs a selection of
      the active member.
    - [Trealigned] types are not accepted. *)
Fixpoint implicit_lifetime_type (tu : translation_unit) (ty : type) : bool :=
  match ty with
  | Tnum _ _ | Tchar_ _ | Tbool | Tenum _ | Tptr _ | Tnullptr | Tfloat_ _
  | Tmember_pointer _ _ => true
  | Tarray ty _ | Tqualified _ ty => implicit_lifetime_type tu ty
  | Tnamed cls =>
      match tu.(types) !! cls with
      | Some (Gstruct st) =>
          bool_decide (st.(s_layout) = POD) && st.(s_trivially_destructible)
      | _ => false
      end
  | _ => false
  end.

Lemma implicit_lifetime_type_qualified tu q ty :
  implicit_lifetime_type tu (Tqualified q ty) = implicit_lifetime_type tu ty.
Proof. done. Qed.

Lemma implicit_lifetime_type_array tu ty n :
  implicit_lifetime_type tu (Tarray ty n) = implicit_lifetime_type tu ty.
Proof. done. Qed.
