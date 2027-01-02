Require Import skylabs.prelude.base.
Require Import skylabs.lang.cpp.syntax.core.
Require Import skylabs.lang.cpp.syntax.types.
Require Import skylabs.lang.cpp.syntax.translation_unit.
Require Import skylabs.lang.cpp.syntax.mtraverse.
Require skylabs.upoly.id.

(** Unit ids can also occur in parameter types and template arguments. *)
Definition without_unit (n : name) : name :=
  (* An index at namespace scope keeps the empty mark without a unit id. *)
  let unmark c := if c is Nanon _ then Nstatic "" c else c in
  let strip (m : id.M name) := id.mk $
    match id.run m with
    | Nglobal (Nstatic _ c) => Nglobal (unmark c)
    | Nscoped p (Nstatic _ c) => Nscoped p (unmark c)
    | n => n
    end in
  id.run $ MTraverse.WithAlignment.traverseN strip
    (fun a t => id.map (Trealigned a) t) false (id.map Tpack_expansion)
    handle_type_traverse handle_expr_traverse n.

(** A conversion function has its declared return type in the short name. *)
Fixpoint short_signature (ret : option type) (n : name) (params : list type) : name :=
  match n with
  | Nkeyed m _ => short_signature ret m params
  | Ninst m args => Ninst (short_signature ret m params) args
  | Nfunction m (Signature _ ar q (SigTemplate r _)) =>
      let origin := match m, ret, r with
                    | Nscoped _ Nop_conv, Some t, _
                    | Nscoped _ Nop_conv, None, Some t => SigConversion t
                    | _, _, _ => SigPlain
                    end in
      Nfunction m (Signature (List.map drop_qualifiers params) ar q origin)
  | _ => n
  end.

Definition short_name_with_return (ret : option type) (n : name) (params : list type) : name :=
  without_unit (short_signature ret n params).

Definition short_name (n : name) (params : list type) : name :=
  short_name_with_return None n params.

Definition short_name_of (n : name) (v : ObjValue) : name :=
  match v with
  | Ofunction f => short_name n (List.map snd f.(f_params))
  | Omethod m => short_name_with_return (Some m.(m_return)) n (List.map snd m.(m_params))
  | Oconstructor c => short_name n (List.map snd c.(c_params))
  | _ => short_name n nil
  end.
