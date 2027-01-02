(*
 * Copyright (c) 2024 BlueRock Security, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)

Require Import skylabs.lang.cpp.parser.prelude.
Require Import skylabs.lang.cpp.parser.lang.

(** * Derived names emitted by cpp2v *)

Module ParserName.

  Definition norm (ts : list type) : list type := List.map normalize_arg_type ts.

  Definition Nfunction (n : name) (q : function_qualifiers.t) (ar : function_arity)
      (ts : list type) : name :=
    core.Nfunction n (Signature (norm ts) ar q SigPlain).

  Definition Nconversion (n : name) (q : function_qualifiers.t) (t : type) : name :=
    core.Nfunction n (signature.conv q t).

  Definition Ntemplate_fn (n : name) (q : function_qualifiers.t) (ar : function_arity)
      (ts : list type) (ret : option type) (ks : list (param_kind_ type)) : name :=
    core.Nfunction n (Signature (norm ts) ar q (SigTemplate ret ks)).

  Definition Nrecord_by_field (nm : ident) : atomic_name :=
    Nfirst_child nm.

  Definition Nenum_by_enumerator (nm : ident) : atomic_name :=
    Nfirst_child nm.

  Definition Nby_first_decl (nm : ident) : atomic_name :=
    Nfirst_decl nm.

  Definition Ndependent (t : type) : name :=
    match t with
    | Tnamed nm => nm
    | _ => Ndependent t
    end.

  Definition Nlocal (n : atomic_name) :=
    Nglobal n. (* TODO: this is incorrect *)

End ParserName.
