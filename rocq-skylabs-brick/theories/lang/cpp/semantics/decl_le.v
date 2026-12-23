(*
 * Copyright (c) 2020-2026 BlueRock Security, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)
Require Import skylabs.prelude.base.
Require Import skylabs.lang.cpp.syntax.

(** * Comparison of declarations

    The boolean comparisons of two declarations of one name: [GlobDecl_le] for
    types and [ObjValue_le] for symbols. The theory of these comparisons, and
    the comparison of translation units, is in [sub_module.v].

    The parser uses these functions to merge the declarations of one name, so
    each AST that cpp2v generates depends on this file, and a change here
    rebuilds all of them. Put lemmas in [sub_module.v].
 *)

(** ** Inclusion of types ([GlobDecl])

    [GlobDecl_le a b] holds when [a] has compatible (but possibly less)
    information than [b].
    For example, [a] might be a type declaration while [b] is a compatible
    definition. *)
Definition GlobDecl_le (a b : GlobDecl) : bool :=
  match a , b with
  | Gtype , Gtype
  | Gtype , Genum _ _ _
  | Gtype , Gunion _
  | Gtype , Gstruct _
  | Gtype , Gunsupported _
  | Gtype , Gopaque _
  | Gtype , Gvstruct _ => true
  | Gunion _ , Gtype
  | Gstruct _ , Gtype => false
  | Gunion u , Gunion u' =>
    bool_decide (u = u')
  | Gstruct s , Gstruct s' =>
    bool_decide (s = s')
  | Genum e _ r , Genum e' _ r' =>
    bool_decide (e = e') && bool_decide (r = r')
  | Gconstant t (Some e) , Gconstant t' (Some e') =>
    bool_decide (t = t') && bool_decide (e = e')
  | Gconstant t (Some _) , Gconstant t' None => false
  | Gconstant t None , Gconstant t' (Some e') =>
    bool_decide (t = t')
  | Gconstant t None , Gconstant t' None =>
    bool_decide (t = t')
  | Gtypedef t , Gtypedef t' =>
    bool_decide (t = t')
  | Gunsupported m , Gunsupported m' => bool_decide (m = m')
  (* An opaque record is only compatible with itself. *)
  | Gopaque o , Gopaque o' => bool_decide (o = o')
  (* Like a struct, a struct with virtual bases is only compatible with itself. *)
  | Gvstruct s , Gvstruct s' => bool_decide (s = s')
  | _ , _ => false
  end.

(** ** Helpers for [ObjValue_le]

    [OrDefault_le ae be a b] holds when the function body [a], with exception
    specification [ae], has compatible (but possibly less) information than
    the function body [b], with exception specification [be]. *)
Definition OrDefault_le {T : Set} `{EqDecision T} (ae be : exception_spec.t) (a b : OrDefault T) : bool :=
  match a , b with
  | Defaulted , Defaulted => bool_decide (ae ⊆ be)
  | Defaulted , CompilerProvided _ => bool_decide (ae ⊆ be)
  | CompilerProvided x , CompilerProvided y
  | UserDefined x , UserDefined y => bool_decide (ae = be /\ x = y)
  | _ , _ => false
  end.

(** [DtorBody_le] is [OrDefault_le] for destructor bodies, except that
    [Defaulted] is not below [CompilerProvided].

    cpp2v prints every implicit or defaulted destructor as [Defaulted], also
    where clang defines it, and rejects one whose body clang did not leave
    empty. A [CompilerProvided] body need not refine [Defaulted].
 *)
Definition DtorBody_le (ae be : exception_spec.t) (a b : OrDefault Stmt) : bool :=
  match a , b with
  | Defaulted , CompilerProvided _ => false
  | _ , _ => OrDefault_le ae be a b
  end.

(** [var_type_le t t'] holds when a variable declared with type [t] may be
    defined with type [t']. [basic.link] lets array declarations differ in the
    presence of a major array bound, as in <<extern int a[];>> against
    <<int a[3];>>; cpp2v puts cv-qualifiers on the element type. The array must
    not be zero-sized: [reference_to] at a zero-sized array type gives only
    validity, less than at an incomplete array type. *)
Definition var_type_le (t t' : type) : bool :=
  match t , t' with
  | Tincomplete_array e , Tarray e' _ => bool_decide (e = e') && negb (zero_sized_array t')
  | _ , _ => bool_decide (t = t')
  end.

(** ** Inclusion of [ObjValue]

    [ObjValue_le a b] holds when [a] has compatible (but possibly less)
    information than [b].
    For example, [a] might be a declaration while [b] is a compatible
    definition.

    Note: We reduce [&&] so that it is lazy in its second argument.
 *)
Definition ObjValue_le (a b : ObjValue) : bool := Eval cbv beta iota zeta delta [ andb ] in
  let drop_norm t := drop_qualifiers $ normalize_type t in
  match a , b with
  | Ovar t oe , Ovar t' oe' =>
    var_type_le t t' &&
      match oe , oe' with
      | global_init.NoInit , global_init.NoInit => true
      | global_init.ImplicitInit , global_init.ImplicitInit => true
      | global_init.ImplicitInit , global_init.Init _ => true
      | global_init.Extern , _ => true
      | global_init.Delayed , global_init.Delayed => true
      | global_init.Init l , global_init.Init r => bool_decide (l = r)
      | _ , _ => false
      end
  | Ofunction f , Ofunction f' =>
    bool_decide (f.(f_cc) = f'.(f_cc)) &&
    bool_decide (f.(f_arity) = f'.(f_arity)) &&
    bool_decide (f.(f_return) = f'.(f_return)) &&
      match f.(f_body) , f'.(f_body) with
      | None , _ =>
        bool_decide (List.map (fun b => drop_norm b.2) f.(f_params) =
                     List.map (fun b => drop_norm b.2) f'.(f_params))
      | Some b , Some b' =>
        bool_decide (f.(f_params) = f'.(f_params)) &&
        bool_decide (f.(f_attrs) = f'.(f_attrs)) &&
        bool_decide (b = b')
      | _ , None => false
      end
  | Omethod m , Omethod m' =>
    bool_decide (m.(m_cc) = m'.(m_cc)) &&
    bool_decide (m.(m_arity) = m'.(m_arity)) &&
    bool_decide (m.(m_class) = m'.(m_class)) &&
    bool_decide (m.(m_this_qual) = m'.(m_this_qual)) &&
    bool_decide (m.(m_return) = m'.(m_return)) &&
    match m.(m_body) , m'.(m_body) with
    | None , _ =>
      bool_decide (List.map (fun b => drop_norm b.2) m.(m_params) =
                   List.map (fun b => drop_norm b.2) m'.(m_params))
    | Some b , Some b' =>
      bool_decide (m.(m_params) = m'.(m_params)) &&
      bool_decide (m.(m_attrs) = m'.(m_attrs)) &&
      OrDefault_le m.(m_exception) m'.(m_exception) b b'
    | _ , None => false
    end
  | Oconstructor c , Oconstructor c' =>
    bool_decide (c.(c_cc) = c'.(c_cc)) &&
    bool_decide (c.(c_arity) = c'.(c_arity)) &&
    bool_decide (c.(c_class) = c'.(c_class)) &&
    match c.(c_body) , c'.(c_body) with
    | None , _ =>
      bool_decide (List.map (fun x => drop_norm x.2) c.(c_params) =
                   List.map (fun x => drop_norm x.2) c'.(c_params))
    | _ , None => false
    | Some x , Some y =>
      bool_decide (c.(c_params) = c'.(c_params)) &&
      OrDefault_le c.(c_exception) c'.(c_exception) x y
    end
  | Odestructor dd , Odestructor dd' =>
    bool_decide (dd.(d_cc) = dd'.(d_cc)) &&
    bool_decide (dd.(d_class) = dd'.(d_class)) &&
    match dd.(d_body) , dd'.(d_body) with
    | None , _ => true
    | _ , None => false
    | Some x , Some y => DtorBody_le dd.(d_exception) dd'.(d_exception) x y
    end
  | _ , _ => false
  end.
