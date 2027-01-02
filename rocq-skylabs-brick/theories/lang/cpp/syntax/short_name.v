Require Import skylabs.prelude.base.
Require Import skylabs.lang.cpp.syntax.core.
Require Import skylabs.lang.cpp.syntax.types.
Require Import skylabs.lang.cpp.syntax.translation_unit.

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
  short_signature ret n params.

Definition short_name (n : name) (params : list type) : name :=
  short_name_with_return None n params.

Definition short_name_of (n : name) (v : ObjValue) : name :=
  match v with
  | Ofunction f => short_name n (List.map snd f.(f_params))
  | Omethod m => short_name_with_return (Some m.(m_return)) n (List.map snd m.(m_params))
  | Oconstructor c => short_name n (List.map snd c.(c_params))
  | _ => short_name n nil
  end.
