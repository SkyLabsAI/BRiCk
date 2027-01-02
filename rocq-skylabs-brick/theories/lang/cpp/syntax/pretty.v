(*
 * Copyright (c) 2024 BlueRock Security, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)
Require Import skylabs.prelude.base.
Require Import skylabs.prelude.pstring.
Require skylabs.upoly.id.

Require Import skylabs.lang.cpp.syntax.core.

(** Pretty printing of C++ terms *)

#[local] Open Scope pstring_scope.

Definition printOO (oo : OverloadableOperator) : PrimString.string :=
  match oo with
  | OOTilde => "~"
  | OOExclaim => "!"
  | OOPlusPlus => "++"
  | OOMinusMinus => "--"
  | OOStar => "*"
  | OOPlus => "+"
  | OOMinus => "-"
  | OOSlash => "/"
  | OOPercent => "%"
  | OOCaret => "^"
  | OOAmp => "&"
  | OOPipe => "|"
  | OOEqual => "="
  | OOLessLess => "<<"
  | OOGreaterGreater => ">>"
  | OOPlusEqual => "+="
  | OOMinusEqual => "-="
  | OOStarEqual => "*="
  | OOSlashEqual => "/="
  | OOPercentEqual => "%="
  | OOCaretEqual => "^="
  | OOAmpEqual => "&="
  | OOPipeEqual => "|="
  | OOLessLessEqual => "<<="
  | OOGreaterGreaterEqual => ">>="
  | OOEqualEqual => "=="
  | OOExclaimEqual => "!="
  | OOLess => "<"
  | OOGreater => ">"
  | OOLessEqual => "<="
  | OOGreaterEqual => ">="
  | OOSpaceship => "<=>"
  | OOComma => ","
  | OOArrowStar => "->*"
  | OOArrow => "->"
  | OOSubscript => "[]"
  | OOAmpAmp => "&&"
  | OOPipePipe => "||"
  | OONew array => if array then " new[]" else " new"
  | OODelete array => if array then " delete[]" else " delete"
  | OOCall => "()"
  | OOCoawait => " coawait"
  end.

Section with_lang.

  Definition showN (n : N) : PrimString.string :=
    pstring.N.to_string n.

  Definition parens (b : PrimString.string) : PrimString.string := "(" ++ b ++ ")".
  Definition angles (b : PrimString.string) : PrimString.string := "<" ++ b ++ ">".

  Section atomic_name.
    Variable top : option PrimString.string.

    Definition with_space (b : PrimString.string) : PrimString.string :=
      if bool_decide (b = "") then "" else " " ++ b.

    Definition printFQ (fq : function_qualifiers.t) : PrimString.string :=
      let c := if function_qualifiers.is_const fq then ["const"] else [] in
      let v := if function_qualifiers.is_volatile fq then ["volatile"] else [] in
      let vc := match function_qualifiers.vc_of fq with
                | Prvalue => []
                | Lvalue => ["&"]
                | Xvalue => ["&&"]
                end in
      concat $ join_sep " " $ (c ++ v ++ vc)%list.

    Fixpoint printAN (an : atomic_name) : PrimString.string :=
      match an with
      | Nid id => id
      | Nctor => default "<ctor>" top
      | Ndtor => if top is Some cls then "~" ++ cls ++ "()" else "<dtor>"
      | Nop o => "operator" ++ printOO o
      | Nop_conv => "operator"
      | Nop_lit i => "operator """"" ++ i
      | Nanon n => "@" ++ showN n
      | Nanonymous => "(anonymous namespace)"
      | Nstatic u c => "[" ++ u ++ "]" ++ printAN c
      | Nfirst_decl n => "@" ++ n
      | Nfirst_child n => "." ++ n
      | Nunsupported_atomic note => "?" ++ note
      end.
  End atomic_name.

  (** A constructor or destructor repeats the last identifier of its class. *)
  Fixpoint topName (nm : name) : option ident :=
    match nm with
    | Nglobal (Nid id) | Nscoped _ (Nid id) => Some id
    | Ninst nm _ | Nkeyed nm _ => topName nm
    | _ => None
    end.

  Fixpoint printKind (k : param_kind_ PrimString.string) : PrimString.string :=
    match k with
    | Ktype => "class"
    | Kvalue t => t
    | Ktemplate ks => "template " ++ angles (concat $ join_sep ", " $ printKind <$> ks) ++ " class"
    | Kpack k => printKind k ++ "..."
    end.

  Definition variadic (ar : function_arity) (ts : list PrimString.string) : list PrimString.string :=
    if ar is Ar_Variadic then (ts ++ ["..."])%list else ts.

  Definition printFunction (base inst : PrimString.string) (s : signature_ PrimString.string)
      : PrimString.string :=
    let params := parens (concat $ join_sep ", " $ variadic s.(sig_arity) s.(sig_params)) in
    let suffix := inst ++ params ++ with_space (printFQ s.(sig_quals)) in
    match s.(sig_origin) with
    | SigPlain => base ++ suffix
    | SigC => "extern ""C"" " ++ base
    | SigConversion t => base ++ " " ++ t ++ suffix
    | SigTemplate ret ks =>
        "template " ++ angles (concat $ join_sep ", " $ printKind <$> ks) ++ " " ++
        base ++ suffix ++ (if ret is Some t then " -> " ++ t else "")
    end.

  Fixpoint printScope (n : name) (s : PrimString.string) : PrimString.string :=
    match n with
    | Ninst n _ | Nkeyed n _ => printScope n s
    | Nfunction _ sig => if signature.is_template sig then parens s else s
    | _ => s
    end.

  Definition printUO (o : overloadable.RUnOp) : PrimString.string :=
    match o with
    | overloadable.Rpreinc => "(++_)"
    | overloadable.Rpostinc => "(_++)"
    | overloadable.Rpredec => "(--_)"
    | overloadable.Rpostdec => "(_--)"
    | overloadable.Rstar => "*"
    | overloadable.Rarrow => "->"
    | overloadable.Runop op =>
        match op with
        | Uminus => "-"
        | Uplus => "+"
        | Unot => "!"
        | Ubnot => "~"
        | Uunsupported n => n
        end
    end.

  Definition printBO (o : overloadable.RBinOp) : PrimString.string :=
    let printBO o :=
      match o with
      | Badd => "+"
      | Band => "&"
      | Bcmp => "<=>"
      | Bdiv => "/"
      | Beq => "=="
      | Bge => ">="
      | Bgt => ">"
      | Ble => "<="
      | Blt => "<"
      | Bmul => "*"
      | Bneq => "!="
      | Bor => "|"
      | Bmod => "%"
      | Bshl => "<<"
      | Bshr => ">>"
      | Bsub => "-"
      | Bxor => "^"
      | Bdotp => ".*"
      | Bdotip => "->*"
      | Bunsupported b => b
      end
    in
    match o with
    | overloadable.Rbinop b => printBO b
    | overloadable.Rassign => "="
    | overloadable.Rassign_op b => printBO b ++ "="
    | overloadable.Rsubscript => "[]"
    | overloadable.Rcomma => ","
    | overloadable.Ror => "||"
    | overloadable.Rand => "&&"
    end.

  Fixpoint printN (nm : name) : PrimString.string :=
    match nm with
    | Nglobal an => printAN None an
    | Ndependent an => printT an
    | Nscoped base Nanonymous => printN base
    | Nscoped base n => printScope base (printN base) ++ "::" ++ printAN (topName base) n
    | Ninst base i =>
        let inst := angles (concat $ join_sep ", " $ List.concat (List.map printTA i)) in
        match base with
        | Nfunction n s => printFunction (printN n) inst
            (id.run $ signature.traverse id (fun t => id.mk (printT t)) s)
        | _ => printN base ++ inst
        end
    | Nfunction n s => printFunction (printN n) ""
        (id.run $ signature.traverse id (fun t => id.mk (printT t)) s)
    | Nkeyed n k => printN n ++ "{" ++ k ++ "}"
    | Nunsupported note => "?" ++ note
    end

  with printTA (ta : temp_arg) : list PrimString.string :=
      match ta with
      | Atype t => [printT t]
      | Avalue e => [printE e]
      | Apack ls => List.concat (List.map printTA ls)
      | Atemplate n => ["<>" ++ printN n]
      | Atemplate_param id => ["<>" ++ id]
      | Aunsupported note => [note]
      end

  with printT (ty : type) : PrimString.string :=
    match ty with
    | Tint => "int"
    | Tuint => "unsigned int"
    | Tchar => "char"
    | Tuchar => "unsigned char"
    | Tschar => "signed char"
    | Tshort => "short"
    | Tushort => "unsigned short"
    | Tlong => "long"
    | Tulong => "unsigned long"
    | Tlonglong => "long long"
    | Tulonglong => "unsigned long long"
    | Tnum int_rank.I128 Signed => "int128_t"
    | Tnum int_rank.I128 Unsigned => "uint128_t"
    | Twchar => "wchar_t"
    | Tchar8 => "char8_t"
    | Tchar16 => "char16_t"
    | Tchar32 => "char32_t"
    | Tfloat => "float"
    | Tfloat16 => "float16"
    | Tfloat128 => "float128"
    | Tdouble => "double"
    | Tlongdouble => "long double"
    | Tbool => "bool"
    | Tnullptr => "nullptr_t"
    | Tptr t => printT t ++ "*"
    | Tref t => printT t ++ "&"
    | Trv_ref t => printT t ++ "&&"
    | Tmember_pointer cls t => printT t ++ " " ++ printT cls ++ "::*"
    | Tqualified q t =>
        concat $ join_sep " " $ (printT t :: (if q_const q then ["const"] else []) ++
        (if q_volatile q then ["volatile"] else []))%list
    | Tvoid => "void"
    | Tarray t n => printT t ++ "[" ++ showN n ++ "]"
    | Tincomplete_array t => printT t ++ "[]"
    | Tvariable_array t e => printT t ++ "[" ++ printE e ++ "]"
    | Tdecltype e => "decltype((" ++ printE e ++ "))"
    | Texprtype e => "decltype(" ++ printE e ++ ")"
    | Tnamed nm | Tenum nm => printN nm
    | Tfunction ft =>
        (parens $ printT ft.(ft_return) ++ "*") ++
        (parens $ concat $ join_sep ", " $ printT <$> ft.(ft_params))
    | Trealigned n t => printT t ++ " __attribute__((aligned(" ++ showN n ++ ")))"
    | Tarch _ note => "?" ++ note
    | Tattributed _ t => "[[?]] " ++ printT t
    | Tunsupported note => "?" ++ note
    | Tauto => "auto"
    | Tparam nm => "$" ++ nm
    | Tpack_expansion t => printT t ++ "..."
    | Tresult_param nm => "decltype(" ++ nm ++ ")"
    | Tresult_global nm => "decltype(" ++ printN nm ++ ")"
    | Tresult_unop op t => "decltype(" ++ printUO op ++ "(?" ++ printT t ++ "))"
    | Tresult_binop op t1 t2 =>
        "decltype(" ++ printBO op ++ "(?" ++ printT t1 ++ ",?" ++ printT t2 ++ "))"
    | Tresult_call _ _
    | Tresult_member_call _ _ _
    | Tresult_parenlist _ _
    | Tresult_member _ _ => "!nyi"
    end
  with printE (e : Expr) : PrimString.string :=
    match e with
    | Eglobal nm _ => printN nm
    | Eparam i => "`" ++ i
    | _ => "!nyi"
    end.

End with_lang.

Definition print_name (input : name) : PrimString.string :=
  printN input.

Definition TEST (nm : name) (result : PrimString.string) : Prop :=
  (print_name nm) = result.

Succeed Example _0 : TEST (Nglobal $ Nid "foo") "foo" := eq_refl.
Succeed Example _0 : TEST (Nfunction (Nglobal (Nop OOPlusPlus)) (signature.plain [])) "operator++()" := eq_refl.
Succeed Example _0 : TEST (Nfunction (Nglobal (Nop (OONew true))) (signature.plain [])) "operator new[]()" := eq_refl.
Succeed Example _0 : TEST (Nfunction (Nglobal (Nop (OONew false))) (signature.plain [])) "operator new()" := eq_refl.
Succeed Example _0 : TEST (Nfunction (Nglobal (Nop (OODelete true))) (signature.plain [])) "operator delete[]()" := eq_refl.
Succeed Example _0 : TEST (Nfunction (Nglobal (Nop (OODelete false))) (signature.plain [])) "operator delete()" := eq_refl.
Succeed Example _0 : TEST (Nfunction (Nglobal (Nop (OOCoawait))) (signature.plain [])) "operator coawait()" := eq_refl.
