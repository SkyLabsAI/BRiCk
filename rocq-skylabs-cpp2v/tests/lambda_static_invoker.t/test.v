From stdpp Require Import fin_maps.
Require Import skylabs.lang.cpp.syntax skylabs.lang.cpp.semantics.

Require test.src_cpp.

#[local] Open Scope pstring_scope.

(** The static invokers of the closure types of a translation unit, with
    their bodies. A static member function is an [Ofunction]. *)
Definition is_invoker (n : name) : bool :=
  match n with
  | Nscoped _ (Nfunction _ f _)
  | Ninst (Nscoped _ (Nfunction _ f _)) _ => bool_decide (f = "__invoke")
  | _ => false
  end.

Definition invokers (tu : translation_unit) : list (obj_name * option FunctionBody) :=
  List.flat_map (fun '(n, o) =>
    match o with
    | Ofunction f => if is_invoker n then [(n, f.(f_body))] else []
    | _ => []
    end) (map_to_list tu.(symbols)).

(** The body of an invoker is a call of the function call operator on a
    closure object without captures, or [Sunsupported]. It is never empty. *)
Eval vm_compute in invokers src_cpp.source.

(** The translation unit has the specializations of the call operator of the
    generic lambda that the invokers call. *)
Definition call_operators (tu : translation_unit) : list obj_name :=
  List.flat_map (fun '(n, o) =>
    match n , o with
    | Ninst (Nscoped _ (Nop _ OOCall _)) _ , Omethod m =>
        if m.(m_body) is Some _ then [n] else []
    | _ , _ => []
    end) (map_to_list tu.(symbols)).

Eval vm_compute in call_operators src_cpp.source.
