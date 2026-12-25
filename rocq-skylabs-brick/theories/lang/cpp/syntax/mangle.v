(*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)
From Stdlib Require Import Uint63.
Require Import skylabs.prelude.base.
Require Import skylabs.prelude.pstring.
Require Import skylabs.lang.cpp.syntax.core.

(** * Itanium name mangling

[mangle n] is the Itanium mangled name
(<https://itanium-cxx-abi.github.io/cxx-abi/abi.html#mangling>) of the variable
or function [n], or [None] if [n] visibly lacks data for it. [mangle_why] gives
the reasons for a [None].

[mangle n] can also be wrong, because some data is missing without a trace in
[n]: a variadic function, <<noexcept>> in a function type, a <<requires>> clause,
an ABI tag, and others (see <<tests/mangle.v>>). Thus always compare the result
with the link name from Clang ([li_symbol]). If the two are equal for each symbol,
then one name cannot denote two symbols, because [mangle] is a function. A bug in
this file can only make the comparison fail. Nothing in the logic depends on this
file yet.

The mangler has two passes. [mangleN] and [mangleT] translate names and types to a
tree of [part]s, in which each node that the ABI can abbreviate has its full
mangling as a key. [emit] then prints the tree, and replaces each node that it
printed before by a back reference (<<S_>>, <<S0_>>, ...). *)

#[local] Open Scope pstring_scope.

Inductive part : Set :=
| Str (s : PrimString.string)
| Sub (key : PrimString.string) (ps : list part)
  (** a substitution candidate *)
| Nest (key : PrimString.string) (ps : list part)
  (** a substitution candidate that is spelled <<N..E>> if it is not
      substituted. As the prefix of another name, the same entity is a [Sub]
      with the same [key]. *)
| Group (key : PrimString.string) (ps : list part)
  (** not a substitution candidate *)
| Err (why : PrimString.string).
  (** the name does not have the data for this part *)

Definition key1 (p : part) : PrimString.string :=
  match p with
  | Str s => s
  | Sub k _ | Nest k _ | Group k _ => k
  | Err why => "?" ++ why
  end.
Definition key (ps : list part) : PrimString.string :=
  concat (List.map key1 ps).
Definition sub (ps : list part) : part := Sub (key ps) ps.
Definition group (ps : list part) : part := Group (key ps) ps.

(** ** Back references *)

Module state.
  Record t : Set := mk
  { subs : list PrimString.string (** last candidate first *)
  ; errs : list PrimString.string }.
End state.

Definition digit36 (n : N) : PrimString.string :=
  PrimString.sub "0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZ" (Uint63.of_Z (Z.of_N n)) 1%uint63.

Fixpoint base36 (fuel : nat) (n : N) (acc : PrimString.string) : PrimString.string :=
  let acc := digit36 (n `mod` 36)%N ++ acc in
  match fuel with
  | S fuel => if (n <? 36)%N then acc else base36 fuel (n / 36)%N acc
  | O => acc
  end.

(** The back reference to the candidate that has [i] candidates before it *)
Definition back_ref (i : nat) : PrimString.string :=
  match i with
  | O => "S_"
  | S i => "S" ++ base36 10 (N.of_nat i) "" ++ "_"
  end.

Fixpoint find_sub (k : PrimString.string) (l : list PrimString.string) : option nat :=
  match l with
  | [] => None
  | k' :: l => if PrimString.compare k k' is Eq then Some (length l) else find_sub k l
  end.

Fixpoint emit (p : part) (st : state.t) {struct p} : PrimString.string * state.t :=
  let emits := fix emits (ps : list part) (st : state.t) :=
    match ps with
    | [] => ("", st)
    | p :: ps =>
        let '(s, st) := emit p st in
        let '(s', st) := emits ps st in
        (s ++ s', st)
    end in
  let candidate k ps (wrap : PrimString.string -> PrimString.string) :=
    match find_sub k st.(state.subs) with
    | Some i => (back_ref i, st)
    | None =>
        let '(s, st) := emits ps st in
        (wrap s, state.mk (k :: st.(state.subs)) st.(state.errs))
    end in
  match p with
  | Str s => (s, st)
  | Err why => ("?", state.mk st.(state.subs) (why :: st.(state.errs)))
  | Group _ ps => emits ps st
  | Sub k ps => candidate k ps (fun s => s)
  | Nest k ps => candidate k ps (fun s => "N" ++ s ++ "E")
  end.

Fixpoint emits (ps : list part) (st : state.t) : PrimString.string * state.t :=
  match ps with
  | [] => ("", st)
  | p :: ps =>
      let '(s, st) := emit p st in
      let '(s', st) := emits ps st in
      (s ++ s', st)
  end.

(** ** Identifiers, operators and builtin types *)

Definition source_name (i : PrimString.string) : PrimString.string :=
  pstring.N.to_string (Z.to_N (Uint63.to_Z (PrimString.length i))) ++ i.

Definition mangle_ident (i : ident) : list part :=
  match index "'" i with
  | None => [Str (source_name i)]
  | Some _ => [Err "local name with an index"]
  end.

(** [unary] is true if the operator has one operand, <<this>> included. *)
Definition mangle_op (unary : bool) (o : OverloadableOperator) : PrimString.string :=
  match o with
  | OOTilde => "co" | OOExclaim => "nt"
  | OOPlusPlus => "pp" | OOMinusMinus => "mm"
  | OOStar => if unary then "de" else "ml"
  | OOPlus => if unary then "ps" else "pl"
  | OOMinus => if unary then "ng" else "mi"
  | OOAmp => if unary then "ad" else "an"
  | OOSlash => "dv" | OOPercent => "rm" | OOCaret => "eo" | OOPipe => "or"
  | OOEqual => "aS" | OOLessLess => "ls" | OOGreaterGreater => "rs"
  | OOPlusEqual => "pL" | OOMinusEqual => "mI" | OOStarEqual => "mL"
  | OOSlashEqual => "dV" | OOPercentEqual => "rM" | OOCaretEqual => "eO"
  | OOAmpEqual => "aN" | OOPipeEqual => "oR"
  | OOLessLessEqual => "lS" | OOGreaterGreaterEqual => "rS"
  | OOEqualEqual => "eq" | OOExclaimEqual => "ne"
  | OOLess => "lt" | OOGreater => "gt" | OOLessEqual => "le" | OOGreaterEqual => "ge"
  | OOSpaceship => "ss" | OOComma => "cm"
  | OOArrowStar => "pm" | OOArrow => "pt" | OOSubscript => "ix"
  | OOAmpAmp => "aa" | OOPipePipe => "oo"
  | OONew array => if array then "na" else "nw"
  | OODelete array => if array then "da" else "dl"
  | OOCall => "cl" | OOCoawait => "aw"
  end.

Definition mangle_num (sz : int_rank.t) (sgn : signed) : PrimString.string :=
  match sz, sgn with
  | int_rank.Ichar, Signed => "a" | int_rank.Ichar, Unsigned => "h"
  | int_rank.Ishort, Signed => "s" | int_rank.Ishort, Unsigned => "t"
  | int_rank.Iint, Signed => "i" | int_rank.Iint, Unsigned => "j"
  | int_rank.Ilong, Signed => "l" | int_rank.Ilong, Unsigned => "m"
  | int_rank.Ilonglong, Signed => "x" | int_rank.Ilonglong, Unsigned => "y"
  | int_rank.I128, Signed => "n" | int_rank.I128, Unsigned => "o"
  end.

Definition mangle_char (c : char_type.t) : PrimString.string :=
  match c with
  | char_type.Cchar => "c" | char_type.Cwchar => "w"
  | char_type.C8 => "Du" | char_type.C16 => "Ds" | char_type.C32 => "Di"
  end.

Definition mangle_float (f : float_type.t) : PrimString.string :=
  match f with
  | float_type.Ffloat16 => "DF16_" | float_type.Ffloat => "f"
  | float_type.Fdouble => "d" | float_type.Flongdouble => "e"
  | float_type.Ffloat128 => "g"
  end.

Definition mangle_cv (c v : bool) : PrimString.string :=
  (if v then "V" else "") ++ (if c then "K" else "").

Definition mangle_fq (q : function_qualifiers.t) : PrimString.string :=
  mangle_cv (function_qualifiers.is_const q) (function_qualifiers.is_volatile q) ++
  match function_qualifiers.vc_of q with
  | Prvalue => "" | Lvalue => "R" | Xvalue => "O"
  end.

Definition mangle_Z (z : Z) : PrimString.string :=
  (if (z <? 0)%Z then "n" else "") ++ pstring.N.to_string (Z.abs_N z).

(** ** Names and types *)

(** The manglings of a name, one for each use *)
Record mangled : Set := Mangled
{ m_prefix : part (** as the scope of another name *)
; m_type : part (** as a type *)
; m_encoding : bool -> list part
  (** as a variable or function, without <<_Z>>. The argument is true if it has
      internal linkage. *)
; m_fun : bool (** a function, so that its members are local names *)
; m_local : option (list part) (** <<Z..E>>, if the name is in a function *)
; m_nest : bool (** the scope is not global or <<::std>>, so <<N..E>> is necessary *)
}.

Definition in_function (m : mangled) : bool :=
  if m.(m_local) is Some _ then true else false.

Definition mangled_err (why : PrimString.string) : mangled :=
  Mangled (Err why) (Err why) (fun _ => [Err why]) false None false.

Section atomic_name.
  Context (mangleT : type -> part).

  Definition is_fun (a : atomic_name) : bool :=
    match a with
    | Nfunction _ _ _ | Nctor _ | Ndtor | Nop _ _ _ | Nop_conv _ _ | Nop_lit _ _ => true
    | _ => false
    end.

  Definition quals_of (a : atomic_name) : PrimString.string :=
    match a with
    | Nfunction q _ _ | Nop q _ _ | Nop_conv q _ => mangle_fq q
    | _ => ""
    end.

  (** [member]: the scope is a class. *)
  Definition unqualified (member : bool) (a : atomic_name) : list part :=
    match a with
    | Nid i | Nfunction _ i _ => mangle_ident i
    | Nctor _ => [Str "C1"]
    | Ndtor => [Str "D1"]
    | Nop _ o ps =>
        let operands := (length ps + if member then 1 else 0)%nat in
        [Str (mangle_op (bool_decide (operands = 1%nat)) o)]
    | Nop_conv _ t => [Str "cv"; mangleT t]
    | Nop_lit i _ => [Str ("li" ++ source_name i)]
    | Nanonymous => [Str "12_GLOBAL__N_1"]
    | Nanon _ => [Err "unnamed type: index"]
    | Nfirst_decl _ => [Err "unnamed type: first declaration"]
    | Nfirst_child _ => [Err "unnamed type: first member"]
    | Nunsupported_atomic why => [Err ("unsupported name: " ++ why)]
    end.

  Definition params_of (a : atomic_name) : list part :=
    match a with
    | Nfunction _ _ ps | Nctor ps | Nop _ _ ps | Nop_lit _ ps =>
        if ps is [] then [Str "v"] else List.map mangleT ps
    | Ndtor | Nop_conv _ _ => [Str "v"]
    | _ => []
    end.
End atomic_name.

Definition is_std (n : name) : bool :=
  if n is Nglobal (Nid i) then bool_decide (i = "std"%pstring) else false.
(** A guess: the name does not say if its scope is a class or a namespace. It
    matters only for the four operators with a unary and a binary form. *)
Definition is_class_scope (n : name) : bool :=
  negb (is_std n) &&
  match n with
  | Nscoped _ Nanonymous | Nglobal Nanonymous => false
  | _ => true
  end.
Definition is_std_template (i : PrimString.string) (n : name) : bool :=
  if n is Nscoped s (Nid j) then is_std s && bool_decide (i = j) else false.

(** <https://itanium-cxx-abi.github.io/cxx-abi/abi.html#mangling-compression> *)
Definition std_abbreviation (k : PrimString.string) : option PrimString.string :=
  if bool_decide (k = "SbIcSt11char_traitsIcESaIcEE") then Some "Ss"
  else if bool_decide (k = "St13basic_istreamIcSt11char_traitsIcEE") then Some "Si"
  else if bool_decide (k = "St13basic_ostreamIcSt11char_traitsIcEE") then Some "So"
  else if bool_decide (k = "St14basic_iostreamIcSt11char_traitsIcEE") then Some "Sd"
  else None.

(** The ABI mangles internal linkage (<<L>>) for a named variable or function with
    namespace scope, but not in an unnamed namespace. A name
    does not record the linkage. *)
Definition linkage (scope : option name) (a : atomic_name) (internal : bool) : list part :=
  let fix in_unnamed (n : name) : bool :=
    match n with
    | Nglobal a => if a is Nanonymous then true else false
    | Nscoped n a => if a is Nanonymous then true else in_unnamed n
    | _ => false
    end in
  let namespace_scope :=
    match scope with
    | None => true
    | Some (Ninst _ _) => false
    | Some n => negb (in_unnamed n)
    end in
  match a with
  | Nid _ | Nfunction _ _ _ => if internal && namespace_scope then [Str "L"] else []
  | _ => []
  end.

Definition with_cv (c v : bool) (p : part) : part :=
  if c || v then sub [Str (mangle_cv c v); p] else p.

  Fixpoint mangleN (n : name) : mangled :=
    let ty := mangleT false false in
    match n with
    | Nglobal a =>
        let u := unqualified ty false a in
        let c := if is_std n then Str "St" else sub u in
        (* <<main>> is not mangled. *)
        let ps := if a is Nfunction _ i _ then if bool_decide (i = "main"%pstring) then []
                  else params_of ty a else params_of ty a in
        Mangled c c (fun i => linkage None a i ++ u ++ ps)%list (is_fun a) None false
    | Nscoped p a =>
        let P := mangleN p in
        let u := unqualified ty (is_class_scope p) a in
        if P.(m_fun) then
          let loc := (Str "Z" :: P.(m_encoding) false ++ [Str "E"])%list in
          let k := key (loc ++ u)%list in
          Mangled (Sub k u) (Sub k (loc ++ u)%list)
            (fun _ => loc ++ u ++ params_of ty a)%list (is_fun a) (Some loc) false
        else
          let ps := P.(m_prefix) :: u in
          let k := key ps in
          let nest := negb (is_std p) in
          let loc := default [] P.(m_local) in
          Mangled (Sub k ps)
            (if P.(m_local) is Some _ then Sub k (loc ++ Str "N" :: ps ++ [Str "E"])%list
             else if nest then Nest k ps else Sub k ps)
            (fun i =>
             let entity := P.(m_prefix) :: (linkage (Some p) a (i && negb (in_function P)) ++ u) in
             loc ++
             (if nest then Str ("N" ++ quals_of a) :: entity ++ [Str "E"] else entity) ++
             params_of ty a)%list
            (is_fun a) P.(m_local) nest
    | Ninst t args =>
        let T := mangleN t in
        let base :=
          if is_std_template "allocator" t then Str "Sa"
          else if is_std_template "basic_string" t then Str "Sb"
          else T.(m_prefix) in
        let ps := (base :: Str "I" :: List.map mangleA args ++ [Str "E"])%list in
        let k := key ps in
        let enc _ :=
          if T.(m_fun) then [Err "function template instance"]
          else if T.(m_local) is Some _ then [Err "local template"]
          else if T.(m_nest) then (Str "N" :: ps ++ [Str "E"])%list
          else ps in
        if std_abbreviation k is Some s then Mangled (Str s) (Str s) enc false None false
        else
          Mangled (Sub k ps) (if T.(m_nest) then Nest k ps else Sub k ps) enc
            T.(m_fun) T.(m_local) T.(m_nest)
    | Ndependent _ => mangled_err "dependent name"
    | Nunsupported why => mangled_err ("unsupported name: " ++ why)
    end

  with mangleA (a : temp_arg) : part :=
    match a with
    | Atype t => mangleT false false t
    | Avalue e => mangleE e
    | Apack args => group (Str "J" :: List.map mangleA args ++ [Str "E"])%list
    | Atemplate n => (mangleN n).(m_type)
    | Atemplate_param _ => Err "template parameter"
    | Aunsupported why => Err ("unsupported template argument: " ++ why)
    end

  with mangleE (e : Expr) : part :=
    let ty := mangleT false false in
    let lit (t : part) (z : Z) := group [Str "L"; t; Str (mangle_Z z); Str "E"] in
    match e with
    | Eint z t => lit (ty t) z
    | Echar c t => lit (ty t) (Z.of_N c)
    | Ebool b => lit (Str "b") (if b then 1 else 0)%Z
    | Eglobal n _ =>
        (* A guess: the parameter can be a pointer or a reference. *)
        let N := mangleN n in
        if N.(m_fun)
        then group (Str "XadL_Z" :: N.(m_encoding) false ++ [Str "EE"])%list
        else Err "template argument: variable or member"
    | Eglobal_member _ _ | Eaddrof _ => Err "template argument: variable or member"
    | _ => Err "template argument: expression"
    end

  (** [mangleT c v t] is [t] with the qualifiers <<const>> (if [c]) and
      <<volatile>> (if [v]). *)
  with mangleT (c v : bool) (t : type) {struct t} : part :=
    let ty := mangleT false false in
    match t with
    | Tqualified q t => mangleT (c || q_const q) (v || q_volatile q) t
    (* The qualifiers of an array are those of its elements. *)
    | Tarray t n => sub [Str ("A" ++ pstring.N.to_string n ++ "_"); mangleT c v t]
    | Tincomplete_array t => sub [Str "A_"; mangleT c v t]
    | _ =>
      with_cv c v
      match t with
      | Tptr t => sub [Str "P"; ty t]
      | Tref t => sub [Str "R"; ty t]
      | Trv_ref t => sub [Str "O"; ty t]
      | Tnum sz sgn => Str (mangle_num sz sgn)
      | Tchar_ c => Str (mangle_char c)
      | Tvoid => Str "v"
      | Tbool => Str "b"
      | Tnullptr => Str "Dn"
      | Tfloat_ f => Str (mangle_float f)
      | Tnamed n | Tenum n => (mangleN n).(m_type)
      | Tfunction (FunctionType r ps as ft) =>
          let variadic := bool_decide (ft.(ft_arity) = Ar_Variadic) in
          let cc := if ft.(ft_cc) is CC_C then [] else [Err "type: calling convention"] in
          sub (cc ++ Str "F" :: ty r ::
               (if ps is [] then if variadic then [] else [Str "v"]
                else List.map ty ps) ++
               [Str (if variadic then "zE" else "E")])%list
      | Tmember_pointer c t => sub [Str "M"; ty c; ty t]
      | Trealigned _ _ => Err "type: alignment"
      | Tarch _ s => Err ("type: architecture-specific: " ++ s)
      | Tattributed _ _ => Err "type: attributes"
      | Tunsupported why => Err ("unsupported type: " ++ why)
      | Tvariable_array _ _ => Err "type: variable array"
      | _ => Err "dependent type"
      end
    end.

(** ** Entry points *)

(** The mangled name, and what [n] does not determine. The name is correct only if
    the list is empty. *)
Definition mangle_why (internal : bool) (n : name)
    : PrimString.string * list PrimString.string :=
  let '(s, st) := emits ((mangleN n).(m_encoding) internal) (state.mk [] []) in
  ("_Z" ++ s, st.(state.errs)).

Definition mangle_link (internal : bool) (n : name) : option PrimString.string :=
  let '(s, errs) := mangle_why internal n in
  if errs is [] then Some s else None.

Definition mangle : name -> option PrimString.string := mangle_link false.
