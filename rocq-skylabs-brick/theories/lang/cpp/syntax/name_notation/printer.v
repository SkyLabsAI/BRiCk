(*
 * Copyright (c) 2024-2025 BlueRock Security, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)
Require Import Stdlib.Numbers.Cyclic.Int63.Uint63.
Require Import skylabs.prelude.base.
Require Import skylabs.prelude.bytestring_core.
Require Import skylabs.prelude.bytestring.
Require Import skylabs.upoly.base.
Require Import skylabs.upoly.upoly.
Require Import skylabs.upoly.option.
Require Import skylabs.lang.cpp.syntax.core.
Require Import skylabs.lang.cpp.syntax.types.
Require Import skylabs.lang.cpp.syntax.name_notation.declarator.
Require Import skylabs.lang.cpp.syntax.pretty.
Require skylabs.lang.cpp.syntax.name_notation.parser.

(* UPSTREAM? *)
Module showN.
  #[local] Open Scope pstring_scope.
  Definition showZ (z : Z) : PrimString.string :=
    (if bool_decide (z < 0)%Z then
      "-" ++ showN (Z.to_N $ Z.opp z)
    else showN $ Z.to_N z).
End showN.

(** Invertible printing of C++ names. *)
Section with_lang.
  Import UPoly.
  #[local] Open Scope pstring_scope.
  Fixpoint sepBy (sep : PrimString.string) (ls : list PrimString.string) : PrimString.string :=
    match ls with
    | nil => ""
    | l :: nil => l
    | l :: ls => l ++ sep ++ sepBy sep ls
    end.
  Definition print_atom (top : option ident) (a : atomic_name) : option PrimString.string :=
    if atomic_name_has_unsupported a then None else Some (printAN top a).

  Definition print_char (c : N) : PrimString.string :=
    let fix hex (fuel : nat) (n : N) :=
      let digit := PrimString.sub "0123456789abcdef" (Uint63.of_Z (Z.of_N (n mod 16))) 1%uint63 in
      match fuel with
      | S fuel => if (n <? 16)%N then digit else hex fuel (n / 16)%N ++ digit
      | O => digit
      end in
    if bool_decide (32 <= c < 127 /\ c <> 39 /\ c <> 92)%N then
      PrimString.make 1%uint63 (Uint63.of_Z (Z.of_N c))
    else "\x" ++ hex (N.size_nat c) c.

  #[warnings="-non-full-mutual"]
  Fixpoint printN (inst : PrimString.string) (nm : name) : option PrimString.string :=
    match nm with
    | Nglobal an => (fun b => b ++ inst) <$> print_atom None an
    | Ndependent an => (fun b => "typename " ++ b ++ inst) <$> printTD false "" false an
    | Nscoped base n =>
        (fun b n => printScope base b ++ "::" ++ n ++ inst) <$>
          printN "" base <*> print_atom (topName base) n
    | Nfunction base s =>
        let sig := signature.traverse (F:=UTypes.option) id
          (fun t => option.inj (printTD false "" false t)) s in
        (* Separate [operator<] from the template argument list. *)
        let inst := match base with
                    | Nglobal (Nop OOLess) | Nscoped _ (Nop OOLess) => with_space inst
                    | _ => inst
                    end in
        (fun b => printFunction b inst) <$> printN "" base <*> option.run sig
    | Nkeyed base k =>
        (* A key next to a named return type belongs to the type. *)
        let space := match base with
          | Ninst (Nfunction _ (Signature _ _ _ (SigTemplate (Some (Tnamed _ | Tenum _)) _))) _ => " "
          | _ => ""
          end in
        (fun b => b ++ space ++ "{" ++ k ++ "}") <$> printN inst base
    | Ninst base i =>
        let fix printTA ta :=
          match ta with
          | Atype t => printTD false "" false t
          | Avalue e => printE e
          | Apack ts =>
              ((fun tas => "..." ++ (angles $ sepBy ", " tas)) <$> traverse printTA ts)
          | Atemplate nm =>
              (fun b => "template " ++ b) <$> printN "" nm
          | Atemplate_param id =>
              mret $ "template $" ++ id
          | Aunsupported note => mfail
          end
        in
        ((fun tas => angles $ sepBy ", " tas) <$> traverse printTA i) ≫= fun tas =>
        printN tas base
    | Nunsupported note => mfail
    end

  (* Carry the abstract declarator towards the base type. A pointer/reference
     declarator needs parentheses when an array or function suffix follows. *)
  with printTD (is_arg : bool) (decl : PrimString.string) (is_prefix : bool)
    (ty : type) : option PrimString.string :=
    if negb (valid_array_bounds ty) then mfail else
    let suffix := if is_prefix then parens decl else decl in
    match ty with
    | Tpack_expansion t => (fun t => t ++ "...") <$> printTD false decl is_prefix t
    | Tptr t => printTD false ("*" ++ decl) true t
    | Tref t =>
        let space := match t with Tref _ | Trv_ref _ => " " | _ => "" end in
        printTD false (space ++ "&" ++ decl) true t
    | Trv_ref t =>
        let space := match t with Tref _ | Trv_ref _ => " " | _ => "" end in
        printTD false (space ++ "&&" ++ decl) true t
    | Tmember_pointer cls t =>
        printTD false "" false cls ≫= fun c =>
        printTD false (" " ++ c ++ "::*" ++ decl) true t
    | Tarray t n => if is_arg then mfail else
        printTD false (suffix ++ "[" ++ showN n ++ "]") false t
    | Tincomplete_array t => if is_arg then mfail else
        printTD false (suffix ++ "[]") false t
    | Tvariable_array t e => if is_arg then mfail else
        printE e ≫= fun n => printTD false (suffix ++ "[" ++ n ++ "]") false t
    | Tfunction ft =>
        if ft.(ft_cc) is CC_C then
          traverse (T:=eta list) (F:=eta option) (printTD true "" false) ft.(ft_params) ≫= fun tas =>
          let sep := if is_prefix then "," else ", " in
          printTD true (suffix ++ parens (sepBy sep $ variadic ft.(ft_arity) tas)) false ft.(ft_return)
        else mfail
    | Tqualified QM _ => mfail
    (* Nested qualification nodes cannot round-trip through the parser. *)
    | Tqualified _ (Tqualified _ _) => mfail
    | Tqualified cv t =>
        if is_arg then mfail else
        let q_ls := ((if q_const cv then ["const"] else []) ++
                     (if q_volatile cv then ["volatile"] else []))%list in
        match t with
        | Tptr _ | Tref _ | Trv_ref _ | Tmember_pointer _ _ =>
            printTD false (" " ++ sepBy " " q_ls ++ decl) is_prefix t
        | _ => (fun t => sepBy " " (q_ls ++ [t])%list) <$> printTD false decl is_prefix t
        end
    | _ => (fun base => base ++ decl) <$>
    match ty with
    | Tint => mret "int"
    | Tuint => mret "unsigned int"
    | Tchar => mret "char"
    | Tuchar => mret "unsigned char"
    | Tschar => mret "signed char"
    | Tshort => mret "short"
    | Tushort => mret "unsigned short"
    | Tlong => mret "long"
    | Tulong => mret "unsigned long"
    | Tlonglong => mret "long long"
    | Tulonglong => mret "unsigned long long"
    | Tnum int_rank.I128 Signed => mret "int128_t"
    | Tnum int_rank.I128 Unsigned => mret "uint128_t"
    | Twchar => mret "wchar_t"
    | Tchar8 => mret "char8_t"
    | Tchar16 => mret "char16_t"
    | Tchar32 => mret "char32_t"
    | Tfloat => mret "float"
    | Tfloat16 => mret "float16"
    | Tfloat128 => mret "float128"
    | Tdouble => mret "double"
    | Tlongdouble => mret "long double"
    | Tbool => mret "bool"
    | Tauto => mret "auto"
    | Tnullptr => mret "nullptr_t"
    | Tvoid => mret "void"
    | Tdecltype e => (fun e => "decltype((" ++ e ++ "))") <$> printE e
    | Texprtype e => (fun e => "decltype(" ++ e ++ ")") <$> printE e
    | Tnamed nm => printN "" nm
    | Tenum nm => PrimString.cat "enum " <$> printN "" nm
    | Tarch _ note => mfail
    | Tattributed _ _ => mfail
    | Tunsupported note => mfail
    | Tparam nm => mret $ "$" ++ nm
    | _ => mfail
    end
    end

  with printE (e : Expr) : option PrimString.string :=
    match e with
    | Eunresolved_unop (Runop Unot) x => PrimString.cat "!" <$> printE x
    | Eunresolved_binop b x y =>
        (fun x y => parens (x ++ " " ++ printBO b ++ " " ++ y)) <$> printE x <*> printE y
    | Eunresolved_initlist None args =>
        (fun args => "{" ++ sepBy ", " args ++ "}") <$> traverse printE args
    | Eunresolved_global nm => printN "" nm
    | Eunresolved_call nm args =>
        (fun n args => n ++ parens (sepBy ", " args)) <$> printN "" nm <*> traverse printE args
    | Ecast (Cdependent t) x =>
        (fun t x => parens t ++ x) <$> printTD false "" false t <*> printE x
    | Eint z ty =>
        let n := showN.showZ z in
        match ty with
        | Tint => mret n
        | Tuint => mret (n ++ "u")
        | Tlong => mret (n ++ "l")
        | Tulong => mret (n ++ "ul")
        | Tlonglong => mret (n ++ "ll")
        | Tulonglong => mret (n ++ "ull")
        | Tbool => mret (n ++ "b")
        | _ => (fun t => parens t ++ n) <$>
            match ty with Tenum nm => printN "" nm | _ => printTD false "" false ty end
        end
    | Echar c ty => (fun prefix => prefix ++ "'" ++ print_char c ++ "'") <$>
        match ty with
        | Tchar => mret ""
        | Tchar8 => mret "u8"
        | Tchar16 => mret "u"
        | Tchar32 => mret "U"
        | Twchar => mret "L"
        | _ => parens <$> printTD false "" false ty
        end
    | Ebool b => mret $ if b then "true" else "false"
    | Enull => mret "nullptr"
    | Ecast (Cnull2ptr t | Cnull2memberptr t) Enull =>
        (fun t => parens t ++ "nullptr") <$> printTD false "" false t
    | Eparam b => mret $ "`" ++ b
    | Eunsupported s Tauto => if PrimString.eqb s "expression" then mret "?" else mfail
    | _ => mfail
    end.

End with_lang.

Definition printT (is_arg : bool) (ty : type) : option PrimString.string :=
  printTD is_arg ""%pstring false ty.

(* Some spellings are ambiguous. For example, [operator C<int>()] converts
   to [C<int>], even when [int] could be a template argument of the operator. *)
Definition print_name (input : name) : option PrimString.string :=
  match printN "" input with
  | Some text =>
      if bool_decide (parser.parse_name text = Some input) then Some text else None
  | None => None
  end.

Lemma print_name_roundtrip (n : name) (text : PrimString.string) :
  print_name n = Some text -> parser.parse_name text = Some n.
Proof.
  unfold print_name. destruct (printN "" n) as [s|] eqn:E; last discriminate.
  destruct (bool_decide (parser.parse_name s = Some n)) eqn:H; last discriminate.
  intros [= <-]. exact (bool_decide_eq_true_1 _ H).
Qed.

Definition print_type (input : type) : option PrimString.string :=
  printT false input.

Module Type TESTS.
  #[local] Definition TEST (input : PrimString.string) (nm : name) : Prop :=
    print_name nm = Some input.

  #[local] Definition Msg : name := Nglobal $ Nid "Msg".

  Succeed Example _0 : TEST "Msg::Msg(int& &)" (Nfunction (Nscoped Msg Nctor) (signature.plain [Tref (Tref Tint)])) := eq_refl.
  Succeed Example _0 : TEST "Msg::Msg(int&& &)" (Nfunction (Nscoped Msg Nctor) (signature.plain [Tref (Trv_ref Tint)])) := eq_refl.
  Succeed Example _0 : TEST "Msg::Msg(int& &&)" (Nfunction (Nscoped Msg Nctor) (signature.plain [Trv_ref (Tref Tint)])) := eq_refl.
  Succeed Example _0 : TEST "Msg::Msg(int&& &&)" (Nfunction (Nscoped Msg Nctor) (signature.plain [Trv_ref (Trv_ref Tint)])) := eq_refl.
  Succeed Example _0 : TEST "operator|(int, int)" (Nfunction (Nglobal (Nop OOPipe)) (signature.plain [Tint;Tint])) := eq_refl.
  Succeed Example _0 : TEST "operator||(int, int)" (Nfunction (Nglobal (Nop OOPipePipe)) (signature.plain [Tint;Tint])) := eq_refl.
  Succeed Example _0 : print_name (Nfunction (Nscoped Msg Nop_conv) (signature.conv function_qualifiers.N (Tconst (Tarray Tint 3)))) = None := eq_refl.
  Succeed Example _0 : TEST "Msg::operator int<int>()" (Ninst (Nfunction (Nscoped Msg Nop_conv) (signature.conv function_qualifiers.N Tint)) [Atype Tint]) := eq_refl.
  Succeed Example _0 : print_name (Ninst (Nfunction (Nscoped Msg Nop_conv) (signature.conv function_qualifiers.N (Tnamed Msg))) [Atype Tint]) = None := eq_refl.
  Succeed Example _0 : TEST "span<const int, 1ull>::span(const int*, unsigned long)"
                         (Nfunction (Nscoped (Ninst (Nglobal (Nid "span")) [Atype (Tqualified QC Tint);
                                                                 Avalue (Eint 1 Tulonglong)]) Nctor) (signature.plain [Tptr (Tqualified QC Tint); Tulong])) := eq_refl.
  Succeed Example _0 : TEST "f<int>(int(*)())" (Ninst (Nfunction (Nglobal (Nid "f")) (signature.plain [Tptr (Tfunction (FunctionType Tint []))])) [Atype Tint]) := eq_refl.
  Succeed Example _0 : TEST "f<int>(int())" (Ninst (Nfunction (Nglobal (Nid "f")) (signature.plain [Tfunction (FunctionType Tint [])])) [Atype Tint]) := eq_refl.
  Succeed Example _0 : TEST "f<int>(int(int))" (Ninst (Nfunction (Nglobal (Nid "f")) (signature.plain [Tfunction (FunctionType Tint [Tint])])) [Atype Tint]) := eq_refl.

  Succeed Example _0 : TEST "operator """"_f(enum foo)" (Nfunction (Nglobal (Nop_lit "_f")) (signature.plain [Tenum $ Nglobal $ Nid "foo"])) := eq_refl.

End TESTS.
