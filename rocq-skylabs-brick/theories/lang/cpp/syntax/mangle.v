(*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)
From Stdlib Require Import Uint63.
Require Import Stdlib.Strings.PrimString.
Require Import skylabs.prelude.base.
Require Import skylabs.prelude.pstring.
Require Import skylabs.lang.cpp.syntax.core.
Require Import skylabs.lang.cpp.syntax.translation_unit.

(** * Itanium name mangling

[mangle_link li n] computes the Itanium link name of [n] or returns [None].
[check_name] compares it with Clang's symbol. Some ABI details, such as ABI
tags, are absent from the signature.
<https://itanium-cxx-abi.github.io/cxx-abi/abi.html#mangling>

[mangleN] and [mangleT] build a tree of [part]s. Each substitution
candidate has its full mangling as a key. [emit] replaces repeated
candidates with back references (<<S_>>, <<S0_>>, ...). *)

#[local] Open Scope pstring_scope.

Inductive part : Set :=
| Str (s : PrimString.string)
| Sub (key : PrimString.string) (ps : list part)
  (** a substitution candidate *)
| Group (key : PrimString.string) (ps : list part)
  (** not a substitution candidate *)
| Err (why : PrimString.string).
  (** the name does not have the data for this part *)

Definition key1 (p : part) : PrimString.string :=
  match p with
  | Str s => s
  | Sub k _ | Group k _ => k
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

Import Uint63Notations.
#[local] Open Scope uint63_scope.

(** Lengths are decimal and substitution indices use base 36. *)
Fixpoint digits (fuel : nat) (base n : int) (acc : PrimString.string) : PrimString.string :=
  let d := PrimString.sub "0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZ" (n mod base) 1 in
  let acc := d ++ acc in
  match fuel with
  | S fuel => if n <? base then acc else digits fuel base (n / base) acc
  | O => acc
  end.

(** The back reference to the candidate that has [i] candidates before it *)
Definition back_ref (i : nat) : PrimString.string :=
  match i with
  | O => "S_"
  | S i => "S" ++ digits 10 36 (Uint63.of_nat i) "_"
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
  let candidate k ps :=
    match find_sub k st.(state.subs) with
    | Some i => (back_ref i, st)
    | None =>
        let '(s, st) := emits ps st in
        (s, state.mk (k :: st.(state.subs)) st.(state.errs))
    end in
  match p with
  | Str s => (s, st)
  | Err why => ("?", state.mk st.(state.subs) (why :: st.(state.errs)))
  | Group _ ps => emits ps st
  | Sub k ps => candidate k ps
  end.

(** ** Identifiers, operators and builtin types *)

Definition source_name (i : PrimString.string) : PrimString.string :=
  digits 18 10 (PrimString.length i) i.

Definition mangle_ident (i : ident) : list part :=
  let len := PrimString.length i in
  (* Avoid conversion to [nat] for short identifiers. *)
  let fix indexed (fuel : nat) (j : int) : bool :=
    match fuel with
    | O => false
    | S fuel =>
        if j =? len then false else
        if PrimString.get i j =? PrimString.get "'" 0 then true else indexed fuel (j+1)
    end in
  if indexed (if len <=? 64 then 64%nat else Uint63.to_nat len) 0
  then [Err "local name with an index"] else [Str (source_name i)].
#[local] Close Scope uint63_scope.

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

Definition is_std (n : name) : bool :=
  if n is Nglobal (Nid i) then bool_decide (i = "std"%pstring) else false.
(** <https://itanium-cxx-abi.github.io/cxx-abi/abi.html#mangling-compression> *)
Definition std_abbreviation (k : PrimString.string) : option PrimString.string :=
  if bool_decide (k = "3std") then Some "St"
  else if bool_decide (k = "St9allocator") then Some "Sa"
  else if bool_decide (k = "St12basic_string") then Some "Sb"
  else if bool_decide (k = "SbIcSt11char_traitsIcESaIcEE") then Some "Ss"
  else if bool_decide (k = "St13basic_istreamIcSt11char_traitsIcEE") then Some "Si"
  else if bool_decide (k = "St13basic_ostreamIcSt11char_traitsIcEE") then Some "So"
  else if bool_decide (k = "St14basic_iostreamIcSt11char_traitsIcEE") then Some "Sd"
  else None.

Definition with_cv (c v : bool) (p : part) : part :=
  if c || v then sub [Str (mangle_cv c v); p] else p.

(** A parameter index is decimal. Zero has an empty sequence number. *)
Definition parameter (i : PrimString.string) : part :=
  let n := List.fold_left (fun n d => (10 * n + (Uint63.to_Z d - 48))%Z)
              (PrimStringAxioms.to_list i) 0%Z in
  if bool_decide (pstring.N.to_string (Z.to_N n) = i) then
    Str ("T" ++ (if n is Z0 then "" else pstring.N.to_string (Z.to_N (n - 1))) ++ "_")
  else Err "parameter without an index".

Definition params (ar : function_arity) (ps : list part) : list part :=
  match ar with
  | Ar_Variadic => (ps ++ [Str "z"])%list
  | Ar_Definite => if ps is [] then [Str "v"] else ps
  end.

(** A function has qualifiers inside the nested name and a bare function
    type after it. Template arguments go between the path and the type. *)
Record mangled : Set := Mangled
{ m_local : list part
; m_path : list part
; m_nest : bool
; m_function : option (PrimString.string * list part) }.

Definition enclose (m : mangled) (q : PrimString.string) : list part :=
  (m.(m_local) ++
   if m.(m_nest) then Str ("N" ++ q) :: m.(m_path) ++ [Str "E"] else m.(m_path))%list.

Definition encoding (m : mangled) : list part :=
  match m.(m_function) with
  | None => enclose m ""
  | Some (q, ts) => (enclose m q ++ ts)%list
  end.

(** A type and the same name as a prefix share a substitution slot. *)
Definition candidate (prefix : bool) (m : mangled) : part :=
  let k := key (m.(m_local) ++ m.(m_path))%list in
  match m.(m_path) with
  | [Sub _ _ as p] => p
  | _ => if std_abbreviation k is Some s then Str s
         else Sub k (if prefix then m.(m_path) else enclose m "")
  end.

Fixpoint unqualified (a : atomic_name) (unary : bool) (ret : option part) : list part :=
  match a with
  | Nid i => mangle_ident i
  | Nctor => [Str "C1"]
  | Ndtor => [Str "D1"]
  | Nop o => [Str (mangle_op unary o)]
  | Nop_conv => [Str "cv"; default (Err "conversion type") ret]
  | Nop_lit i => [Str ("li" ++ source_name i)]
  | Nanonymous => [Str "12_GLOBAL__N_1"]
  | Nstatic _ c =>
      let u := unqualified c unary ret in
      if c is Nid _ then Str "L" :: u else u
  | Nanon _ => [Err "unnamed type: index"]
  | Nfirst_decl _ => [Err "unnamed type: first declaration"]
  | Nfirst_child _ => [Err "unnamed type: first member"]
  | Nunsupported_atomic why => [Err ("unsupported name: " ++ why)]
  end.

Definition component (internal : bool) (scope : option (name * mangled))
    (a : atomic_name) (u : list part) (fn : option (PrimString.string * list part)) : mangled :=
  let linked := match a with
    | Nid _ => if internal then Str "L" :: u else u
    | _ => u
    end in
  match scope with
  | None => Mangled [] linked false fn
  | Some (p, m) =>
      if m.(m_function) is Some _ then
        Mangled (Str "Z" :: encoding m ++ [Str "E"])%list u false fn
      else
        let local := match p, m.(m_local) with
                     | Ninst _ _, _ | _, _ :: _ => true
                     | _, _ => false
                     end in
        Mangled m.(m_local) (candidate true m :: if local then u else linked) (negb (is_std p)) fn
  end.

(** Clang prefixes a function template argument with the parameter
    declaration when the argument does not determine that declaration. *)
Fixpoint decl (ty : type -> part) (k : param_kind) : part :=
  match k with
  | Ktype => Str "Ty"
  | Kvalue t => group [Str "Tn"; ty t]
  | Ktemplate ks => group (Str "Tt" :: List.map (decl ty) ks ++ [Str "E"])%list
  | Kpack k => group [Str "Tp"; decl ty k]
  end.

Fixpoint declaration (d : part) (k : param_kind) (a : temp_arg) : list part :=
  match k, a with
  | Kpack Ktype, _ => []
  | Kpack _, Apack [] => [d]
  | Kpack k, Apack (a :: _) => declaration d k a
  | Kvalue t, _ => if is_dependentT t then [d] else []
  | Ktemplate _, Atemplate_param _ => [d]
  | _, _ => []
  end.

Fixpoint mangleN (internal : bool) (n : name) {struct n} : mangled :=
  let ty := mangleT false false in
  let plain scope a :=
    component internal scope a (unqualified a false None)
      (if a is Ndtor then Some ("", [Str "v"]) else None) in
  let fail why := Mangled [] [Err why] false None in
  match n with
  | Nglobal a => plain None a
  | Nscoped p a => plain (Some (p, mangleN false p)) a
  | Nfunction base (Signature ts ar q origin) =>
      let r := match origin with
               | SigPlain | SigC => None
               | SigConversion t => Some (ty t)
               | SigTemplate ret _ => option_map ty ret
               end in
      let fn scope a :=
        (* A single parameter in a namespace is the operand. In a class
           it is the second operand. A reference can also name a class. *)
        let u := match ts, scope, a, q with
          | [], _, _, _ | [_], None, _, _ | [_], _, Nstatic _ _, _ => unqualified a true r
          | [(Tnamed _ | Tenum _ | Tparam _ | Tref _ | Trv_ref _ | Tpack_expansion _)],
              Some (p, _), Nop (OOPlus | OOMinus | OOStar | OOAmp), function_qualifiers.N =>
              if is_std p then unqualified a true r
              else [Err "operator: class or namespace scope"]
          | _, _, _, _ => unqualified a false r
          end in
        let ps := params ar (List.map ty ts) in
        let suffix := match a, r with
          | Nop_conv, _ => ps
          | _, Some t => t :: ps
          | _, None => ps
          end in
        component internal scope a u (Some (mangle_fq q, suffix)) in
      match base with
      | Nglobal (Nid i as a) =>
          if bool_decide (i = "main"%pstring \/ origin = SigC)
          then Mangled [] (mangle_ident i) false (Some ("", []))
          else fn None a
      | Nglobal a => fn None a
      | Nscoped p a => fn (Some (p, mangleN false p)) a
      | Nkeyed _ _ => fail "nested keyed name"
      | _ => fail "function without an atomic name"
      end
  | Ninst t args =>
      let m := mangleN internal t in
      let ps := match t with
        | Nfunction _ (Signature _ _ _ (SigTemplate _ ks)) =>
            let kinds := List.map (fun k =>
              (k, declaration (decl ty k) k)) ks in
            let fix combine (ks : list (param_kind * (temp_arg -> list part)))
                (args : list temp_arg) {struct args} : list part :=
              match args, ks with
              | a :: args, (k, prefix) :: ks =>
                  (prefix a ++ mangleA (Some k) a :: combine ks args)%list
              | [], [] => []
              | _, _ => [Err "template argument count"]
              end in
            combine kinds args
        | _ => List.map (mangleA None) args
        end in
      Mangled m.(m_local) (candidate true m :: Str "I" :: ps ++ [Str "E"])%list
        m.(m_nest) m.(m_function)
  | Ndependent t => Mangled [] [ty t] false None
  | Nkeyed _ _ => fail "nested keyed name"
  | Nunsupported why => fail ("unsupported name: " ++ why)
  end

with mangleA (k : option param_kind) (a : temp_arg) {struct a} : part :=
  match a with
  | Atype t => mangleT false false t
  | Avalue e =>
      let x := mangleE e in
      match e with
      | Ecast (Cnull2ptr t | Cnull2memberptr t) Enull =>
          group [Str "L"; mangleT false false t; Str "0E"]
      (* A reference uses the declaration itself. A pointer uses its address. *)
      | Eglobal _ _ =>
          match k with
          | Some (Kvalue (Tref _) | Kpack (Kvalue (Tref _))) => x
          | Some _ => group [Str "Xad"; x; Str "E"]
          | None => Err "declaration argument: missing parameter type"
          end
      | Eparam _ | Eglobal_member _ _ | Eaddrof _ => group [Str "X"; x; Str "E"]
      (* Keep literals and reject conversions. The parameter type of a
         class template is absent from its name. *)
      | _ => x
      end
  | Apack args => group (Str "J" :: List.map (mangleA k) args ++ [Str "E"])%list
  | Atemplate _ => Err "template argument: missing template head"
  | Atemplate_param i => sub [parameter i]
  | Aunsupported why => Err ("unsupported template argument: " ++ why)
  end

with mangleE (e : Expr) {struct e} : part :=
  let ty := mangleT false false in
  let lit t z := group [Str "L"; t; Str (mangle_Z z); Str "E"] in
  match e with
  | Eint z t => lit (ty t) z
  | Echar c t => lit (ty t) (Z.of_N c)
  | Ebool b => lit (Str "b") (if b then 1 else 0)%Z
  | Enull => Str "LDn0E"
  | Eparam i => parameter i
  | Eglobal n _ | Eglobal_member n _ | Eaddrof (Eglobal n _) =>
      group (Str (if e is Eglobal _ _ then "L_Z" else "adL_Z") ::
             encoding (mangleN false n) ++ [Str "E"])%list
  | _ => Err "template expression"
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
    | Tvariable_array t e => sub [Str "A"; mangleE e; Str "_"; mangleT c v t]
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
      | Tnamed n | Tenum n => candidate false (mangleN false n)
      | Tfunction (FunctionType r ps as ft) =>
          if ft.(ft_cc) is CC_C then
            sub (Str "F" :: ty r :: params ft.(ft_arity) (List.map ty ps) ++ [Str "E"])%list
          else Err "type: calling convention"
      | Tmember_pointer c t =>
          let cls := ty c in
          (* A member function type has a separate slot for each class. *)
          let p := ty t in
          let member := match t, p with
            | Tfunction _, Sub k ps => Sub ("#" ++ key1 cls ++ k) ps
            | _, p => p
            end in
          sub [Str "M"; cls; member]
      | Trealigned _ _ => Err "type: alignment"
      | Tarch _ s => Err ("type: architecture-specific: " ++ s)
      | Tattributed _ _ => Err "type: attributes"
      | Tunsupported why => Err ("unsupported type: " ++ why)
      | Tparam i => sub [parameter i]
      | Tpack_expansion t => sub [Str "Dp"; ty t]
      | Tauto => Str "Da"
      | Tdecltype e => sub [Str "DT"; mangleE e; Str "E"]
      | Texprtype e => sub [Str "Dt"; mangleE e; Str "E"]
      | _ => Err "dependent type"
      end
    end.

(** ** Checking link names *)

(** A unit-specific index says nothing about linkage. An unnamed
    namespace accounts for internal linkage when Clang reports it. *)
Fixpoint path_mark (internal : bool) (n : name) : bool :=
  let marked a := match a with
    | Nstatic _ (Nanon _) => false
    | Nstatic _ _ => true
    | Nanonymous => internal
    | _ => false
    end in
  match n with
  | Nglobal a => marked a
  | Nscoped n a => marked a || path_mark internal n
  | Nfunction n _ | Ninst n _ | Nkeyed n _ => path_mark internal n
  | _ => false
  end.

Variant name_status : Set :=
| Verified
| Unverified (why : list PrimString.string)
| Wrong (expected : PrimString.string).

(** Return the mangled name or a verdict that needs no comparison.
    When checking, [compare_symbol] accepts an optional [L] from Clang. *)
Definition mangle_why (checking : bool) (li : link_info) (n : name)
    : PrimString.string + name_status :=
  let internal := li.(li_internal) in
  let marked := path_mark internal n in
  if marked && negb internal then inr (Wrong "internal linkage") else
  if checking && negb li.(li_mangled) then inr Verified else
  match n with
  | Nkeyed _ k => inl k
  | _ =>
      let infer := negb checking && internal && negb marked in
      let '(s, st) := emit (Group "" (encoding (mangleN infer n))) (state.mk [] []) in
      if st.(state.errs) is [] then inl ("_Z" ++ s) else inr (Unverified st.(state.errs))
  end.

Definition mangle_link (li : link_info) (n : name) : option PrimString.string :=
  if mangle_why false li n is inl s then Some s else None.

#[local] Open Scope uint63_scope.
(** At a mismatch, skip an extra [L] or a tag [B] with a positive decimal
    length and that many bytes. Accept the remaining suffix at an extra [Q].
    This byte comparison can also skip bytes inside an identifier. [link_check]
    compares whole symbols across units. An inherited constructor needs its
    base class, which is absent from the signature. *)
Definition compare_symbol (s sym : PrimString.string) : name_status :=
  let len := PrimString.length sym in
  let byte := PrimString.get sym in
  let fix go (fuel : nat) (i j : int) : name_status :=
    match fuel with
    | O => Wrong s
    | S k =>
      if i =? len then if j =? PrimString.length s then Verified else Wrong s else
      if byte i =? PrimString.get s j then go k (i+1) (j+1) else
      if byte i =? PrimString.get "L" 0 then go k (i+1) j else
      if byte i =? PrimString.get "Q" 0 then Verified else
      if (byte i =? PrimString.get "B" 0) && in_range_incl "1" "9" (byte (i+1)) then
        let fix tag (fuel : nat) (p n : int) : name_status :=
          match fuel with
          | S f => if in_range_incl "0" "9" (byte p) then
                     tag f (p+1) (10*n + byte p - PrimString.get "0" 0)
                   else if (0 <? n) && (n <=? len-p) then go k (p+n) j else Wrong s
          | O => Wrong s
          end in tag 19%nat (i+1) 0
      else if bool_decide (PrimString.sub s (j-1) 2 = "C1") &&
              bool_decide (PrimString.sub sym (i-1) 3 ∈ ["CI1"; "CI2"])
           then Unverified ["inherited constructor"] else Wrong s
    end in go (S (Z.to_nat (Uint63.to_Z len))) 0 0.
#[local] Close Scope uint63_scope.

Definition check_name (li : link_info) (n : name) : name_status :=
  match mangle_why true li n with
  | inr status => status
  | inl s => if bool_decide (s = li.(li_symbol)) then Verified else
             if n is Nkeyed _ _ then Wrong s else compare_symbol s li.(li_symbol)
  end.

Record name_report : Set := Report
{ verified : nat
; unverified : list (PrimString.string * list PrimString.string)
; wrong : list (PrimString.string * PrimString.string) }.

Definition counts (r : name_report) : nat * nat * nat :=
  (r.(verified), length r.(unverified), length r.(wrong)).

(** [symbol_links] is in reverse source order. Only mangled links enter the report. *)
Definition report_links (links : list (name * link_info)) : name_report :=
  List.fold_left (fun r '(n, li) =>
    if li.(li_mangled) then
      match check_name li n with
      | Verified => Report (S r.(verified)) r.(unverified) r.(wrong)
      | Unverified why =>
          Report r.(verified) ((li.(li_symbol), why) :: r.(unverified)) r.(wrong)
      | Wrong s => Report r.(verified) r.(unverified) ((li.(li_symbol), s) :: r.(wrong))
      end
    else r) links (Report 0 [] []).

Definition report (tu : translation_unit) : name_report := report_links tu.(symbol_links).
