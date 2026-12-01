(*
 * Copyright (c) 2024-2025 BlueRock Security, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)

Require Import skylabs.prelude.base.
Require Import skylabs.prelude.error.
Require Import skylabs.prelude.lens.
Require Import skylabs.upoly.upoly.
Require skylabs.upoly.readerT.
Require Import skylabs.lang.cpp.syntax.
Require Import skylabs.lang.cpp.syntax.mtraverse.

#[local] Notation translation_unit := translation_unit.translation_unit.

(** * Resolving aliases *)
(**
Expand type aliases using the alias information stored within a
[translation_unit].

NOTE: The current implementation relies on the fact that aliases
are already removed from definitions, e.g.
<<
using T = int;
using U = T;
>>
will be represented the same way as
<<
using T = int;
using U = int;
>>
This avoids the potential for loops and makes de-aliasing structurally
recursive. Without this, we would need to rely on fuel (or well-foundedness
arguments) to fully de-alias a type/name.
*)

#[local] Open Scope monad_scope.
#[local] Notation M := (trace.M Error.t).

#[local] Definition scoped : Set -> Set := readerT.M bool M.

Module internal.
  Import UPoly.

  (** cpp2v erases alignment everywhere inside a name. The reader switches
      to that context before traversing the name, including names whose
      lookup will subsequently expand another alias. *)
  Definition with_name (n : scoped name) : scoped name :=
    readerT.local (fun _ => true) n.

  Definition realign (n : N) (t : scoped type) : scoped type :=
    readerT.mk $ fun in_name : bool =>
      let t := readerT.run t in_name in
      if in_name then t else trace.map (Trealigned n) t.

  (** Alias definitions already have their aliases expanded. Inside a name
      we still need to erase alignment, including under pointer types. *)
  Definition erase_alignment : type -> M type :=
    MTraverse.WithAlignment.traverseT (F:=M) id (fun _ t => t)
      (handle_type_traverse (F:=M)) (handle_expr_traverse (F:=M)).

  Section resolve.
    Context (tu : translation_unit).

    Definition handle_Tnamed (_ : name) (traverse : unit -> scoped name) : scoped type :=
      readerT.mk $ fun in_name : bool =>
        trace.bind (fun nm => match translation_unit.resolve_type tu nm with
                              | Some t => if in_name then erase_alignment t else trace.ret t
                              | None => trace.ret (Tnamed nm)
                              end) (readerT.run (traverse ()) in_name).
    Definition handle_Tref (_ : type) (traverse : unit -> scoped type) : scoped type :=
      tref QM <$> traverse ().
    Definition handle_Trv_ref (_ : type) (traverse : unit -> scoped type) : scoped type :=
      trv_ref QM <$> traverse ().

    Definition handle_type : type_handler scoped :=
      (handle_type_traverse
       &: _handle_Tnamed  .= handle_Tnamed
       &: _handle_Tref    .= handle_Tref
       &: _handle_Trv_ref .= handle_Trv_ref)%lens.
  End resolve.
End internal.

Section resolve.
  Import MTraverse.WithAlignment.
  Context (tu : translation_unit).

  #[local] Notation USE f x :=
    (readerT.run (f internal.with_name internal.realign
       (internal.handle_type tu) (handle_expr_traverse (F:=scoped)) x) false)
    (only parsing).

  Definition resolveT t := USE traverseT t.
  Definition resolveE e := USE traverseE e.
  Definition resolveTA a := USE traverseTA a.
  Definition resolveS s := USE traverseS s.
  Definition resolveVD d := USE traverseD d.
  #[local] Definition resolveN n := USE traverseN n.

  (** Resolve a type name in a translation unit. *)
  Definition resolveTN (n : name) : M type :=
    resolveT $ Tnamed n.

  (** Resolve the name of a **value** in a translation unit.
      This uses the information in the alias table to attempt to resolve the symbol.
      If the symbol is not found, then the dealiased symbol is returned but namespace
      aliases are not resolved, because there is no way to know where the (unfound)
      definition is supposed to live.
   *)
  Definition resolveValue (n : name) : M name :=
    trace.map (fun n =>
       match translation_unit.resolve_value tu n with
       | None => n
       | Some n => n
       end) $ resolveN n.
End resolve.

Succeed Example _1 :
  let tu := empty_tu abi.abi_default in
  trace.runO (resolveValue tu "test(int& &)") = Some ("test(int&)"%cpp_name) := eq_refl.
Succeed Example _1 :
  let tu := empty_tu abi.abi_default in
  trace.runO (resolveValue tu "test(int&& &)") = Some ("test(int&)"%cpp_name) := eq_refl.
Succeed Example _1 :
  let tu := empty_tu abi.abi_default in
  trace.runO (resolveValue tu "test(int& &&)") = Some ("test(int&)"%cpp_name) := eq_refl.
Succeed Example _1 :
  let tu := empty_tu abi.abi_default in
  trace.runO (resolveValue tu "test(int&& &&)") = Some ("test(int&&)"%cpp_name) := eq_refl.
Succeed Example _1 :
  let tu := empty_tu abi.abi_default in
  trace.runO (resolveValue tu "test(const int)") = Some ("test(int)"%cpp_name) := eq_refl.
Succeed Example _1 :
  let tu := empty_tu abi.abi_default in
  trace.runO (resolveValue tu "test(volatile int, const int&)") = Some ("test(int, const int&)"%cpp_name) := eq_refl.

Succeed Example _vec_alias_canon :
  let tu0 := empty_tu abi.abi_default in
  let tu :=
    {| types := <[ Nglobal (Nid "v4di_u") := Gtypedef (Trealigned 1 (Tvector Tlonglong 4)) ]> tu0.(types)
     ; symbols := tu0.(symbols)
     ; namespace_aliases := tu0.(namespace_aliases)
     ; initializer := tu0.(initializer)
     ; asserts := tu0.(asserts)
     ; abi := tu0.(abi)
     ; msymbols := tu0.(msymbols)
     ; mtypes := tu0.(mtypes)
     ; maliases := tu0.(maliases)
     ; minstances := tu0.(minstances)
     ; dropped_symbols := tu0.(dropped_symbols) |} in
  trace.runO (resolveValue tu (Nglobal (Nfunction function_qualifiers.N "f" [Tptr (Tconst (Tnamed (Nglobal (Nid "v4di_u"))))]))) =
    Some (Nglobal (Nfunction function_qualifiers.N "f" [Tptr (Tconst (Tvector Tlonglong 4))])) := eq_refl.
