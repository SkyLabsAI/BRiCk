(*
 * Copyright (C) 2023-2025 BlueRock Security, Inc.
 *
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)
Require Import stdpp.prelude.
Require Import skylabs.prelude.base.
Require Import skylabs.upoly.upoly.
Require Import skylabs.upoly.option.
Require Import skylabs.upoly.list.
Require Import skylabs.prelude.parsec.
Require Import skylabs.lang.cpp.syntax.core.
Require Import skylabs.lang.cpp.syntax.types.
Require skylabs.lang.cpp.syntax.pretty.
Require Import skylabs.lang.cpp.syntax.name_notation.declarator.
Require Import Stdlib.Strings.PrimString.
Require Import skylabs.prelude.pstring.
Require Import Stdlib.Numbers.Cyclic.Int63.Uint63.
Require Import skylabs.lang.cpp.syntax.translation_unit.

(** ** A parser for C++ names.

    This does not currently support all of C++ names, e.g. those
    that contain expressions. In general, it may be difficult to support
    some expressions.
 *)

Import Uint63Notations.
Definition alpha_char (b : char63) : bool :=
     in_range_incl "a" "z" b
  || in_range_incl "A" "Z" b
  || (b =? "_".(char63_wrap))%char63%uint63.

Definition digit_char (b : char63) : bool :=
  (("0".(char63_wrap) ≤? b) && (b ≤? "9".(char63_wrap)))%char63%uint63.

Definition ident_char (b : char63) : bool :=
  alpha_char b || digit_char b.

Module internal.
  Import parsec.
  Import UPoly.

  #[local] Open Scope monad_scope.

  Section with_M.
    Context {Mbase : Type -> Type}.
    Context {RET : MRet Mbase} {FMAP : FMap Mbase} {AP : Ap Mbase} {MBIND : MBind Mbase}.

    Notation M := (parsec.M@{Set _ _ _ _ _ _ _ _} (Uint63.int * PrimString.string) Mbase).

    Fixpoint get_ident (s : PrimString.string) (start len : int) (f : char63 -> bool) (fuel : nat)
      : int * PrimString.string :=
      let idx := (start + len)%uint63 in
      match fuel with
      | 0 => (start + len, PrimString.sub s start len)
      | S fuel =>
          if ltb idx (PrimString.length s) then
            let c := PrimString.get s idx in
            if f c then
              get_ident s start (len + 1)%uint63 f fuel
            else
              (start + len, PrimString.sub s start len)
          else
            (start + len, PrimString.sub s start len)
      end%uint63.

    Definition token (first rest : char63 -> bool) : M PrimString.string :=
      let* '(idx, str) := stateT.get in
      let* _ := char first in
      let '(fin, s) := get_ident str idx 1%uint63 rest 1000 in
      stateT.put (fin, str) *> mret s.

    Definition reserved (i : PrimString.string) : bool :=
      List.existsb (PrimString.eqb i)
        ["const";"volatile";"char";"signed";"unsigned";"float";"double";"int";"long";"short";
         "typename";"class";"struct";"union";"nullptr";"auto";"for";"while";"do";"try";"catch"]%pstring.

    Definition ident : M PrimString.string :=
      let* i := token alpha_char ident_char in
      if reserved i then mfail else
      (exact_bs "'" *> ((fun n => i ++ "'" ++ n)%pstring <$> token digit_char digit_char)) <|> mret i.

    Notation exact bs := (exact_bs bs).

    Definition with_spaces {T} (p : M T) : M T :=
      let* _ := ws in
      let* x := p in
      let* _ := ws in
      mret x.

    Definition spaced (s : PrimString.string) : M unit :=
      with_spaces $ exact s.

    (* a maximal identifier *)
    Definition keyword_no_ws (s : PrimString.string) : M unit :=
      let* _ := exact s in
      let* '(i, str) := stateT.get in
      (* [get] returns zero at the end of the string. *)
      if ident_char (PrimString.get str i) then mfail else mret ().

    Definition keyword (b : PrimString.string) : M unit :=
      with_spaces (keyword_no_ws b).

    Definition punct_char (c : char63) : Prop :=
      in_range_incl_excl "!" "0" c \/
      in_range_excl      "9" "A" c \/
      in_range_excl      "Z" "a" c \/
      in_range_excl      "z" 127%uint63 c.

    Definition space_char (c : char63) : Prop :=
      c ∈ [9; 10; 11; 12; 13; 32]%uint63.

    (* TODO: ideally, i would like to say that this does not contain additional characters. *)
    Definition op_token (s : PrimString.string) : M unit :=
      spaced s.

    Definition decimal : M N :=
      let make ls := fold_left (fun acc x => 10 * acc + x)%N ls 0%N in
      make <$> plus ((fun x => Z.to_N $ to_Z $ x - "0".(char63_wrap))%char63%uint63 <$> digit).

    Definition param_id : M PrimString.string :=
      (let* i := ident in
       (exact ":auto" *> mret (i ++ ":auto")%pstring) <|> mret i) <|>
      token digit_char digit_char.

    Definition parse_qualifiers : M function_qualifiers.t :=
      let quals :=
        star (anyOf $ [const function_qualifiers.Nc <$> keyword "const";
                       const function_qualifiers.Nv <$> keyword "volatile";
                       const function_qualifiers.Nr <$> op_token "&&";
                       const function_qualifiers.Nl <$> op_token "&"]) in
      fold_right function_qualifiers.join function_qualifiers.N <$> quals.

    Definition basic_types : list (list PrimString.string * type) :=
      let s_or_u_l (b : list PrimString.string) (s u : type) :=
        [(b, s); ("signed" :: b, s); ("unsigned" :: b, u)]%pstring
      in
      let s_or_u b := s_or_u_l [b] in
      [ (["bool"], Tbool)
      ; (["void"], Tvoid)
      ; (["wchar_t"], Twchar_t)
      ; (["char8_t"], Tchar8_t)
      ; (["char16_t"], Tchar16_t)
      ; (["char32_t"], Tchar32_t)
      ; (["char"], Tchar)
      ; (["unsigned"; "char"], Tuchar)
      ; (["signed"; "char"], Tschar)
      ; (["uint128_t"], Tuint128_t)
      ; (["int128_t"], Tint128_t) ]%pstring ++
      s_or_u "int128"%pstring Tint128_t Tuint128_t ++
      s_or_u "__int128"%pstring Tint128_t Tuint128_t ++
      s_or_u_l ["short";"int"]%pstring Tshort Tushort ++
      s_or_u "short"%pstring Tshort Tushort ++
      s_or_u "int"%pstring Tint Tuint ++
      s_or_u_l ["long";"long";"int"]%pstring Tlonglong Tulonglong ++
      s_or_u_l ["long";"long"]%pstring Tlonglong Tulonglong ++
      s_or_u_l ["long";"int"]%pstring Tlong Tulong ++
      s_or_u "long"%pstring Tlong Tulong ++
      [ (["unsigned"], Tuint)
      ; (["signed"], Tint)
      ; (["nullptr_t"], Tnullptr)
      ; (["auto"], Tauto)
      ; (["float16"], Tfloat16)
      ; (["float128"], Tfloat128)
      ; (["float"], Tfloat)
      ; (["double"], Tdouble)
      ; (["long"; "double"], Tlongdouble) ]%pstring.

    Fixpoint interleave {A} (p : A) (ls : list A) : list A :=
      match ls with
      | nil => p :: nil
      | l :: ls => p :: l :: interleave p ls
      end.

    #[local] Definition basic_type_otree :=
      Eval vm_compute in keyword_set.compile 1000 $ (fun '(x,y) => (interleave None (List.map Some x), y)) <$> @basic_types.

    Definition basic_type : M type :=
      Eval red in
      match basic_type_otree as X return X = basic_type_otree -> _ with
      | None => fun pf => ltac:(exfalso; inversion pf)
      | Some o => fun _ =>
        let token x := match x with
                       | None => ws
                       | Some b => keyword_no_ws b
                       end in
        keyword_set.interp token o
      end eq_refl.

    Definition operators : list (PrimString.string * OverloadableOperator) :=
      (* this is used in an early commit manner, so longer operators
         need to come first
         TODO: list is incomplete
       *)
      [ ("~", OOTilde)
      ; ("<=>", OOSpaceship)
      ; ("!=", OOExclaimEqual)
      ; ("!", OOExclaim)
      ; ("++", OOPlusPlus)
      ; ("--", OOMinusMinus)
      ; ("&&", OOAmpAmp)
      ; ("||", OOPipePipe)
      ; ("==", OOEqualEqual)
      ; ("=", OOEqual)
      ; ("<<=", OOLessLessEqual)
      ; (">>=", OOGreaterGreaterEqual)
      ; ("<=", OOLessEqual)
      ; ("<<", OOLessLess)
      ; (">=", OOGreaterEqual)
      ; (">>", OOGreaterGreater)
      ; ("+=", OOPlusEqual)
      ; ("-=", OOMinusEqual)
      ; ("%=", OOPercentEqual)
      ; ("/=", OOSlashEqual)
      ; ("*=", OOStarEqual)
      ; ("&=", OOAmpEqual)
      ; ("|=", OOPipeEqual)
      ; ("^=", OOCaretEqual)
      ; ("->*", OOArrowStar)
      ; ("->", OOArrow)
      ; ("<", OOLess)
      ; (">", OOGreater)
      ; ("[]", OOSubscript)
      ; ("()", OOCall)
      ; ("new[]", OONew true)
      ; ("delete[]", OODelete true)
      ; ("new", OONew false)
      ; ("delete", OODelete false)
      ; ("co_await", OOCoawait)
      ; ("coawait", OOCoawait)
      ; (",", OOComma)
      ; ("*", OOStar)
      ; ("+", OOPlus)
      ; ("-", OOMinus)
      ; ("/", OOSlash)
      ; ("%", OOPercent)
      ; ("&", OOAmp)
      ; ("^", OOCaret)
      ; ("|", OOPipe)
      ]%pstring.

    Definition operator : M OverloadableOperator :=
      let* _ := ws in
      let* res := (anyOf $ (fun '(lex, syn) => const syn <$> exact lex) <$> operators) in
      let* _ := ws in
      mret res.

    Definition get_args (ls : list type) : list type :=
      match ls with
      | [Tvoid] => []
      | _ => to_arg_type <$> ls
      end.

    Definition NEXT {T} (n : nat) (f : nat -> M T) : M T :=
      match n with
      | 0 => mfail
      (* Build the recursive parser only when it receives input. *)
      | S n => stateT.mk (fun st => stateT.runp (f n) st)
      end.

  End with_M.

  Notation STREAM := (Uint63.int * PrimString.string)%type.
  Notation TKN := PrimString.char63.

  #[local] Definition M := (parsec.M STREAM (eta option)).

  #[local] Instance M_ret : MRet M := _.
  #[local] Instance M_map : FMap M := _.
  #[local] Instance M_ap : Ap M := _.
  #[local] Instance M_bind : MBind M := _.
  #[local] Instance M_alt : Alternative M := _.

  Definition run {T} (m : M T) (str : PrimString.string) : option (STREAM * T) :=
    match parsec.run_bs m (0%uint63, str) with
    | Some (Datatypes.Some (rest, result)) => Some (rest, result)
    | _ => None
    end.

  Definition run_full {T} (p : M T) (str : PrimString.string) : option T :=
    let m : M T := (fun x _ => x) <$> p <*> eos in
    fmap (M:=eta option) (fun '(_,b) => b) $ run m str.

  Notation exact bs := (exact_bs bs).

  (* The printer checks field names often. A path of identifiers needs
     no declarator parser. [operator] starts a special component. *)
  Definition ident_path (s : PrimString.string) : option name :=
    (let fix path (fuel : nat) (idx : int) (scope : atomic_name -> name) :=
      if alpha_char (PrimString.get s idx) then
        let '(pos, i) := get_ident s idx 1 ident_char 1000 in
        if reserved i || PrimString.eqb i "operator" then None else
        let n := scope (Nid i) in
        if pos =? PrimString.length s then Some n else
        match fuel with
        | S fuel => if PrimString.eqb (PrimString.sub s pos 2) "::"
                    then path fuel (pos + 2) (Nscoped n) else None
        | O => None
        end
      else None
    in path 1000%nat 0 Nglobal)%uint63.

  Definition parens {T} (m : M T) : M T := quoted (spaced "(") (spaced ")") m.

  Definition commit {T U} (test : M T) (yes : T -> M U) (no : M U) : M U :=
    let* yn := optional test in
    match yn with
    | Some y => yes y
    | None => no
    end.

  Section with_lang.
    Variant Result : Set :=
    | NoCheck
    | Unknown
    | Alias (_ : type)
    | IsEnum
    | IsStruct.
    Variable resolve_name : name -> Result.

    Section body.
      Variable parse_type : unit -> M type.
      Variable parse_name : bool -> M name.
      Variable parse_expr : unit -> M Expr.

      Definition parse_args : M (list type * function_arity) :=
        (spaced "()" *> mret ([], Ar_Definite)) <|>
        parens (
          (spaced "..." *> mret ([], Ar_Variadic)) <|>
          (let* ts := sepBy (spaced ",") (parse_type ()) in
           let* dots := optional (spaced "," *> spaced "...") in
           mret (get_args ts, if dots is Some _ then Ar_Variadic else Ar_Definite))).

      Definition parse_fun_ty : M (type -> type) :=
        let* '(args, ar) := parse_args in
        mret (fun ret_ty => Tfunction (FunctionType (ft_arity:=ar) ret_ty args)).

      Definition parse_postfix_type (conversion : bool) : M (type -> type) :=
        let pointer :=
          (spaced "&&" *> mret Trv_ref) <|>
          (spaced "&" *> mret Tref) <|>
          (spaced "*" *> mret Tptr) <|>
          (keyword "const" *> mret (tqualified QC)) <|>
          (keyword "volatile" *> mret (tqualified QV)) <|>
          (let* nm := parse_name true in
           let* _ := spaced "::" in
           let* _ := spaced "*" in
           mret (Tmember_pointer (Tnamed nm))) in
        let suffix :=
          let array_entry :=
            (exact "]" *> mret Tincomplete_array) <|>
              (let* n := decimal in
               let* _ := exact "]" in
               mret (fun x => Tarray x n))  <|>
              (let* n := parse_expr () in
               let* _ := exact "]" in
               mret (fun x => Tvariable_array x n))
          in
          (ws *> exact "[" *> array_entry <* ws) <|>
          (if conversion then mfail else parse_fun_ty) in
        (* Suffixes bind more tightly than pointer operators. Parentheses
           reverse that order: ["int *[3]"] and ["int (*)[3]"] are distinct.
           A nonempty declarator inside parentheses distinguishes grouping
           from a function's (possibly empty) parameter list. *)
        let suffixes := fun (ps : list (type -> type)) => fold_right compose (fun t : type => t) ps in
        let entry := fix entry (fuel : nat) : M (type -> type) :=
          (* No declarator starts at the end of a parameter or a template argument. *)
          let* '(i, str) := stateT.get in
          let c := PrimString.get str i in
          if (i =? PrimString.length str)%uint63 ||
             (c =? ")".(char63_wrap))%char63%uint63 ||
             (c =? ",".(char63_wrap))%char63%uint63 ||
             (c =? ">".(char63_wrap))%char63%uint63 then mfail else
          (let* p := pointer in
           let* rest := optional (NEXT fuel entry) in
           mret (match rest with None => p | Some rest => compose rest p end)) <|>
          (let* grouped := parens (NEXT fuel entry) in
           let* post := star suffix in
           mret (compose grouped (suffixes post))) <|>
          (suffixes <$> plus suffix)
        in
        (fun rest => match rest with None => (fun t => t) | Some rest => rest end) <$> optional (entry 100).

      Definition name_for_parse (def : name -> type) (opt : option ()) (nm : name) : M type :=
        match resolve_name nm return M type with
        | NoCheck => mret $ def nm
        | Alias ty => mret ty
        | IsEnum => match def nm return M type with
                    | Tenum _ as def => mret def
                    | Tnamed _ =>
                        match opt with
                        | None => mret $ Tenum nm
                        | _ => mfail
                        end
                    | _ => mfail
                    end
        | IsStruct => match def nm with
                      | Tnamed _ as def => mret def
                      | Tenum _ => match opt with
                                   | None => mret $ Tnamed nm
                                   | _ => mfail
                                   end
                      | _ => mfail
                      end
        | Unknown => mfail
        end.

      Fixpoint template_arg (fuel : nat) : M temp_arg :=
        commit (keyword "template") (fun _ =>
          (exact "$" *> (Atemplate_param <$> param_id)) <|> (Atemplate <$> parse_name false))
        $ (Avalue <$> parse_expr ()) <|> (Atype <$> parse_type ()) <|>
          quoted (spaced "...<") (spaced ">")
            (Apack <$> sepBy (spaced ",") (NEXT fuel template_arg)).

      Definition angles {A} (p : M A) : M (list A) :=
        quoted (spaced "<") (ws *> exact ">") (sepBy (spaced ",") p).

      Definition instantiate (n : name) (args : option (list temp_arg)) : name :=
        if args is Some ts then Ninst n ts else n.

      Definition expression_constant : M Expr :=
        keyword "?" *> mret (Eunsupported "expression" Tauto).

      Fixpoint unresolved (fuel : nat) : M Expr :=
        let sub := NEXT fuel unresolved in
        let args := sepBy (spaced ",") (parse_expr () <|> sub) in
        let op := anyOf $ (fun b => spaced (pretty.printBO b) *> mret b) <$>
          [Rbinop Beq; Rbinop Bneq; Rbinop Bge; Rbinop Ble; Rbinop Bgt; Rbinop Blt; Rand; Ror] in
        expression_constant <|>
        (Eunresolved_initlist None <$> quoted (spaced "{") (spaced "}") args) <|>
        (spaced "!" *> (Eunresolved_unop (Runop Unot) <$> sub)) <|>
        parens (let* x := sub in let* b := op in Eunresolved_binop b x <$> sub) <|>
        let* n := parse_name true in
        let n := if n is Ndependent t then Ndependent' t else n in
        commit (parens args)
          (fun args => mret (Eunresolved_call n args)) (mret (Eunresolved_global n)).

      (* A conversion type ends before the parameter list of the operator. *)
      Definition parse_type' (conversion : bool) : M type :=
        let* quals :=
          star ((keyword "const" *> mret (tqualified QC)) <|>
                (keyword "volatile" *> mret (tqualified QV))) in
        let* _ := optional (keyword "typename") in
        let* t :=
          basic_type <|>
          (keyword "decltype" *> parens
            ((Tdecltype <$> parens (unresolved 100)) <|> (Texprtype <$> unresolved 100))) <|>
          (parens (parse_type ()) <* not (spaced "::")) <|>
          (exact "$" *> (let* var := param_id in
                         let inst := optional (angles (template_arg 10) <* ws) in
                         let* args := inst in
                         let* nested := star (exact "::" *> (pair <$> ident <*> inst)) in
                         let n := instantiate (Ndependent (Tparam var)) args in
                         let step n '(i, args) := instantiate (Nscoped n (Nid i)) args in
                         mret (Tnamed' (fold_left step nested n)))) <|>
          (commit (exact "#" <|> keyword "enum")
             (fun e => let* n := parse_name true in name_for_parse Tenum (Some e) n)
           $ let* kw := optional (keyword "struct" <|> keyword "class") in
             let* n := parse_name true in
             if n is Ndependent t then mret t else name_for_parse Tnamed kw n)
        in
        let* post := parse_postfix_type conversion in
        let t := post (List.fold_right (fun f x => f x) t quals) in
        let* dots := optional (spaced "...") in
        if valid_array_bounds t then mret (if dots is Some _ then Tpack_expansion t else t)
        else mfail.

      Fixpoint parse_kind (fuel : nat) : M param_kind :=
        (let* k := (keyword "class" *> mret Ktype) <|>
                   (keyword "template" *> (Ktemplate <$> angles (NEXT fuel parse_kind)) <* keyword "class") in
         commit (spaced "...") (fun _ => mret (Kpack k)) (mret k)) <|>
        ((fun t => if t is Tpack_expansion t then Kpack (Kvalue t) else Kvalue t)
          <$> parse_type ()).

      (* A template key can contain nested requires-expressions. *)
      Definition keyed (n : name) : M name :=
        commit (exact "{") (fun _ =>
          let* '(start, s) := stateT.get in
          let fix scan (fuel depth : nat) : M unit :=
            match fuel with
            | O => mfail
            | S fuel =>
                let* c := any in
                if (c =? "}".(char63_wrap))%char63%uint63 then
                  if depth is S d then scan fuel d else mret ()
                else scan fuel (if (c =? "{".(char63_wrap))%char63%uint63 then S depth else depth)
            end in
          let* _ := scan (Uint63.to_nat (PrimString.length s - start)%uint63) 0 in
          let* '(stop, _) := stateT.get in
          let len := (stop - start - 1)%uint63 in
          if (len =? 0)%uint63 then mfail else mret (Nkeyed n (PrimString.sub s start len))) (mret n).

      (* In a type, a parameter list belongs to the declarator unless the
         function is a scope, as in [f(int)::L]. *)
      Definition component_body (in_type : bool) (ks : option (list param_kind))
          (last : option PrimString.string) (scoped : atomic_name -> name) : M name :=
        let inst := angles (template_arg 10) in
        let function a args origin :=
          let* '(ts, ar) := parse_args in
          let* q := parse_qualifiers in
          let a := match a, q with
                   | Nid i, function_qualifiers.N =>
                       if bool_decide (last = Some i) then Nctor else a
                   | _, _ => a
                   end in
          let* _ := match a, ts, q with
                    | Nop_conv, _ :: _, _ => mfail
                    | Nop_lit _, _, function_qualifiers.N => mret ()
                    | Nop_lit _, _, _ => mfail
                    | _, _, _ => mret ()
                    end in
          let* origin :=
            match ks, a with
            | Some ks, Nctor => mret (SigTemplate None ks)
            | Some ks, _ => spaced "->" *> ((fun t => SigTemplate (Some t) ks) <$> parse_type ()) <* ws
            | None, _ => mret origin
            end in
          let n := Nfunction (scoped a) (Signature ts ar q origin) in
          let* n := keyed (instantiate n args) in
          let* _ := if in_type then not (not (spaced "::")) else mret () in
          mret n
        in
        let op _ :=
          (let* a := (Nop <$> operator) <|> (exact """""" *> ws *> (Nop_lit <$> ident)) in
           let* args := optional inst in function a args SigPlain) <|>
          (* A conversion template gives its target after the arrow. *)
          (let* origin := if ks is Some _ then mret SigPlain else SigConversion <$> parse_type' true in
           let* args := optional inst in function Nop_conv args origin)
        in
        commit (keyword "operator") op
        $ commit (exact "<ctor>") (fun _ =>
            let* args := optional inst in function Nctor args SigPlain)
        $ commit (exact "<dtor>") (fun _ => keyed (scoped Ndtor))
        $ commit (op_token "~") (fun _ =>
            let* i := ident in
            let* '(ts, _) := parse_args in
            let* _ := parse_qualifiers in
            if bool_decide (last = Some i /\ ts = []) then keyed (scoped Ndtor) else mfail)
        $ let* a :=
            commit (exact "(anonymous namespace)") (fun _ => mret Nanonymous)
            $ commit (exact "@") (fun _ => (Nanon <$> decimal) <|> (Nfirst_decl <$> ident))
            $ commit (exact ".") (fun _ => Nfirst_child <$> ident) (Nid <$> ident) in
          let* args := optional inst in
          (if a is Nid _ then function a args SigPlain else mfail) <|>
            keyed (instantiate (scoped a) args).

      Definition component (in_type : bool) (ks : option (list param_kind))
          (scope : option name) : M name :=
        let scoped := match scope with None => Nglobal | Some n => Nscoped n end in
        let unit_char c := negb (c =? "]".(char63_wrap))%char63%uint63 in
        let* u := optional (quoted (exact "[") (exact "]") (token unit_char unit_char <|> mret ""%pstring)) in
        (* A marked function cannot be a constructor. *)
        component_body in_type ks (if u is Some _ then None else scope ≫= pretty.topName)
          (fun a => scoped (if u is Some u then Nstatic u a else a)).

      Definition parse_name' (in_type : bool) : M name :=
        commit (keyword "typename") (fun _ => Ndependent <$> parse_type ()) $
        let* ks := optional (keyword "template" *> angles (parse_kind 100) <* ws) in
        let* _ := optional (op_token "::") in
        let* root :=
          (keyword "extern" *> spaced """C""" *>
            ((fun i => Nfunction (Nglobal (Nid i)) signature.c) <$> ident)) <|>
          (parens (parse_name false) <* not (not (spaced "::"))) <|>
          component in_type ks None in
        let fix path (fuel : nat) (n : name) : M name :=
          commit (spaced "::" *> component in_type ks (Some n))
            (fun n => NEXT fuel (fun fuel => path fuel n))
            (match ks, n with
             | None, _ | Some _, Nfunction _ _ | Some _, Ninst (Nfunction _ _) _
             | Some _, Nkeyed _ _ => mret n
             | _, _ => mfail
             end)
        in path 1000 root.

    Definition parse_z : M Z :=
      let num sgn n :=
        match sgn with
        | None => Z.of_N n
        | Some _ => Z.opp $ Z.of_N n
        end
      in
      num <$> optional (op_token "-") <*> decimal.

    Definition escape_table : list (TKN * TKN) := Eval vm_compute in
      (fun x => (char63_wrap x.1, char63_wrap x.2)) <$>
        [("\", "\")%char63;
         ("n", wrap_char63 13%uint63);
         ("t", wrap_char63 9%uint63);
         ("r", wrap_char63 10%uint63)]%char63.

    Definition cpp_char : M N :=
      let get : M TKN :=
        let* c := char (fun _ => true) in
        if bool_decide (c = "\".(char63_wrap))%char63 then
          let* c := char (fun _ => true) in
          match list_find (fun k_v => k_v.1 = c) escape_table with
          | None => mfail
          | Some k_v => mret k_v.2.2
          end
        else
          mret c
      in
      let hex :=
        let* c := char (fun _ => true) in
        match pstring.index (PrimString.make 1 c) "0123456789abcdef" with
        | Some i => mret (Z.to_N (to_Z i))
        | None => mfail
        end in
      (exact "\x" *> (fold_left (fun n d => 16 * n + d)%N <$> plus hex <*> mret 0%N)) <|>
      ((fun x => Z.to_N $ to_Z x) <$> get).


    Definition parse_expr' : M Expr :=
      let* _ := ws in
      let int_literal :=
        let* num := parse_z in
        let* suffix := optional (anyOf [(const Tlonglong <$> keyword "ll");
                                        (const Tlong <$> keyword "l");
                                        (const Tulonglong <$> keyword "ull");
                                        (const Tulong <$> keyword "ul");
                                        (const Tuint <$> keyword "u");
                                        (const Tbool <$> keyword "b")]) in
        let ty :=
          match suffix with
          | None => Tint
          | Some ty => ty
          end
        in
        mret $ Eint num ty
      in
      let character ty := (fun c => Echar c ty) <$> exact "'" *> cpp_char <* exact "'" in
      let char_literal :=
        let* ty := optional (anyOf [(const Tchar8 <$> keyword "u8");
                                     (const Tchar16 <$> keyword "u");
                                     (const Tchar32 <$> keyword "U");
                                     (const Twchar <$> keyword "L")]) in
        let ty : type :=
          match ty with
          | None => Tchar
          | Some t => t
          end
        in
        character ty
      in
      let simple_literal :=
        anyOf [(const (Ebool true) <$> keyword "true");
                 (const (Ebool false) <$> keyword "false");
                 (const Enull <$> keyword "nullptr")]
      in
      let param := (fun _ => Eparam) <$> exact "`" <*> param_id in
      let cast_literal :=
        let* t := parens (parse_type ()) in
        match t with
        | Tptr _ => keyword "nullptr" *> mret (Ecast (Cnull2ptr t) Enull)
        | Tmember_pointer _ _ => keyword "nullptr" *> mret (Ecast (Cnull2memberptr t) Enull)
        | _ =>
            (* A named integral type in a cast denotes an enumeration. *)
            let t := if t is Tnamed n then Tenum n else t in
            ((fun z => Eint z t) <$> parse_z) <|>
            character t <|>
            (Ecast (Cdependent t) <$> unresolved 100)
        end in
      int_literal <|> char_literal <|> simple_literal <|> param <|> cast_literal <|> expression_constant.
    End body.

    Fixpoint parse_type (fuel : nat) :=
      parse_type' (fun _ => NEXT fuel parse_type) (fun b => NEXT fuel (parse_path b))
        (fun _ => NEXT fuel parse_expr) false
    with parse_path (in_type : bool) (fuel : nat) {struct fuel} :=
      parse_name' (fun _ => NEXT fuel parse_type) (fun b => NEXT fuel (parse_path b))
        (fun _ => NEXT fuel parse_expr) in_type
    with parse_expr (fuel : nat) :=
      parse_expr' (fun _ => NEXT fuel parse_type) (fun b => NEXT fuel (parse_path b))
        (fun _ => NEXT fuel parse_expr).

    Definition parse_name := parse_path false.

  End with_lang.

  #[global] Arguments Result : clear implicits.

  Definition check (tu : translation_unit) (n : name) :=
    match tu.(types) !! n with
    | None => Unknown
    | Some gd =>
        match gd with
        | Gunion _ | Gstruct _ => IsStruct
        | Genum _ _ _ => IsEnum
        | Gtypedef t => Alias t
        | _ => NoCheck
        end
    end.
  Definition no_check : name -> Result :=
    fun _ => NoCheck.

End internal.

Definition parse_name_with (tu : translation_unit) (input : PrimString.string) : option name :=
  internal.run_full (internal.parse_name (internal.check tu) 1000) input.

Definition parse_type_with (tu : translation_unit) (input : PrimString.string) : option type :=
  internal.run_full (internal.parse_type (internal.check tu) 1000) input.

Definition parse_name (input : PrimString.string) : option name :=
  match internal.ident_path input with
  | Some n => Some n
  | None => internal.run_full (internal.parse_name internal.no_check 1000) input
  end.

Definition parse_type (input : PrimString.string) : option type :=
  internal.run_full (internal.parse_type internal.no_check 1000) input.

Module Type TESTS.
  #[local] Definition TEST (input : PrimString.string) (nm : name) : Prop :=
    (parse_name input) = Some nm.
  #[local] Definition TEST_fail (input : PrimString.string) : Prop :=
    (parse_name input) = None.
  #[local] Definition TEST_type (input : PrimString.string) (nm : type) : Prop :=
    (parse_type input) = Some nm.

  #[local] Definition Msg : name := Nglobal $ Nid "Msg".

  Succeed Example _0 : TEST "Msg::operator = (const Msg&)" (Nfunction (Nscoped Msg (Nop OOEqual)) (signature.plain [Tref (Tconst (Tnamed $ Nglobal (Nid "Msg")))])) := eq_refl.
  Succeed Example _0 : TEST "Msg::operator = (const Msg&&)" (Nfunction (Nscoped Msg (Nop OOEqual)) (signature.plain [Trv_ref (Tconst (Tnamed $ Nglobal (Nid "Msg")))])) := eq_refl.
  Succeed Example _0 : TEST "Msg::operator int() const" (Nfunction (Nscoped Msg Nop_conv) (signature.conv function_qualifiers.Nc Tint)) := eq_refl.
  Succeed Example _0 : TEST "Msg::operator int() const volatile" (Nfunction (Nscoped Msg Nop_conv) (signature.conv function_qualifiers.Ncv Tint)) := eq_refl.
  Succeed Example _0 : TEST "Msg::operator int() &" (Nfunction (Nscoped Msg Nop_conv) (signature.conv function_qualifiers.Nl Tint)) := eq_refl.

  Succeed Example _0 : TEST ("foo_client(int(&)[2], int const*, bool*, int**, char*" ++ ")")%pstring (Nfunction (Nglobal (Nid "foo_client")) (signature.plain [Tref (Tarray Tint 2); Tptr (Tconst Tint); Tptr Tbool; Tptr (Tptr Tint); Tptr Tchar])) := eq_refl.
  Succeed Example _0 : TEST "f<int>(#e1, #e2)" (Ninst (Nfunction (Nglobal (Nid "f")) (signature.plain [Tenum (Nglobal (Nid "e1")); Tenum (Nglobal (Nid "e2"))])) [Atype Tint]) := eq_refl.
  Succeed Example _0 : TEST "f(int[], const int[3])" (Nfunction (Nglobal (Nid "f")) (signature.plain [Tptr Tint; Tptr (Tconst Tint)])) := eq_refl.
  Succeed Example _0 : TEST "f(const volatile int[], int[3])" (Nfunction (Nglobal (Nid "f")) (signature.plain [Tptr (Tqualified QCV Tint); Tptr Tint])) := eq_refl.
  Succeed Example _0 : TEST "f(void)" (Nfunction (Nglobal (Nid "f")) (signature.plain [])) := eq_refl.
  Succeed Example _0 : TEST "::f(void)" (Nfunction (Nglobal (Nid "f")) (signature.plain [])) := eq_refl.
  Succeed Example _0 : TEST "operator """"_f(enum ::foo)" (Nfunction (Nglobal (Nop_lit "_f")) (signature.plain [Tenum $ Nglobal $ Nid "foo"])) := eq_refl.
  Succeed Example _0 : TEST "operator """" _f(enum ::foo)" (Nfunction (Nglobal (Nop_lit "_f")) (signature.plain [Tenum $ Nglobal $ Nid "foo"])) := eq_refl.

  Succeed Example _0 : TEST "::f(enum ::foo)" (Nfunction (Nglobal (Nid "f")) (signature.plain [Tenum $ Nglobal $ Nid "foo"])) := eq_refl.
  Succeed Example _0 : TEST "::f(struct ::foo)" (Nfunction (Nglobal (Nid "f")) (signature.plain [Tnamed $ Nglobal $ Nid "foo"])) := eq_refl.
  Succeed Example _0 : TEST "::f(class ::foo)" (Nfunction (Nglobal (Nid "f")) (signature.plain [Tnamed $ Nglobal $ Nid "foo"])) := eq_refl.
  Succeed Example _0 : TEST "::f(::foo)" (Nfunction (Nglobal (Nid "f")) (signature.plain [Tnamed $ Nglobal $ Nid "foo"])) := eq_refl.
  Succeed Example _0 : TEST ("CpuSet::forall(void (" ++ "*" ++ ")(int)) const")%pstring
                 (Nfunction (Nscoped (Nglobal (Nid "CpuSet")) (Nid "forall")) (signature.qual function_qualifiers.Nc [Tptr $ Tfunction (FunctionType Tvoid [Tint])])) := eq_refl.
  Succeed Example _0 : TEST ("CpuSet::forall(void (C::*" ++ ")(int)) const")%pstring
                         (Nfunction (Nscoped (Nglobal (Nid "CpuSet")) (Nid "forall")) (signature.qual function_qualifiers.Nc [Tmember_pointer (Tnamed (Nglobal $ Nid "C")) $ Tfunction (FunctionType Tvoid [Tint])])) := eq_refl.

  Succeed Example _0 : TEST ("CpuSet::forall(void (C::*" ++ ")(int), ...) const")%pstring
                         (Nfunction (Nscoped (Nglobal (Nid "CpuSet")) (Nid "forall")) (Signature [Tmember_pointer (Tnamed (Nglobal $ Nid "C")) $ Tfunction (FunctionType Tvoid [Tint])] Ar_Variadic function_qualifiers.Nc SigPlain)) := eq_refl.
  Succeed Example _0 : TEST ("CpuSet::forall(void (C::*" ++ ")(int, ...), ...) const")%pstring
                         (Nfunction (Nscoped (Nglobal (Nid "CpuSet")) (Nid "forall")) (Signature [Tmember_pointer (Tnamed (Nglobal $ Nid "C")) $ Tfunction (FunctionType (ft_arity:=Ar_Variadic) Tvoid [Tint])] Ar_Variadic function_qualifiers.Nc SigPlain)) := eq_refl.
  Succeed Example _0 : TEST ("Foo::Foo(int Foo::*" ++ ")")%pstring (Nfunction (Nscoped (Nglobal (Nid "Foo")) Nctor) (signature.plain [Tmember_pointer (Tnamed (Nglobal (Nid "Foo"))) Tint])) := eq_refl.

  Succeed Example _0 : TEST "foo(unsigned int128, int128)" (Nfunction (Nglobal (Nid "foo")) (signature.plain [Tuint128_t; Tint128_t])) := eq_refl.

  Succeed Example _0 : TEST "foo(unsigned, signed, char,unsigned char,signed char,short, short int, unsigned short, unsigned short int, signed short, signed short int, int, unsigned int, signed int, long, long int, unsigned long, unsigned long int, signed long, signed long int, long long, long long int, unsigned long long, unsigned long long int, signed long long, signed long long int)" (Nfunction (Nglobal (Nid "foo")) (signature.plain [Tuint;Tint;Tchar; Tuchar; Tschar; Tshort; Tshort; Tushort; Tushort; Tshort; Tshort; Tint; Tuint; Tint; Tlong; Tlong; Tulong; Tulong; Tlong; Tlong; Tlonglong; Tlonglong;Tulonglong;Tulonglong;Tlonglong;Tlonglong])) := eq_refl.

  Succeed Example _0 : TEST "foo(char8_t, char16_t, char32_t, wchar_t, char)" (Nfunction (Nglobal (Nid "foo")) (signature.plain [Tchar8_t; Tchar16_t; Tchar32_t; Twchar_t; Tchar])) := eq_refl.

  Succeed Example _0 : TEST "foo(int(int))" (Nfunction (Nglobal (Nid "foo")) (signature.plain [Tfunction (FunctionType Tint [Tint])])) := eq_refl.
  Succeed Example _0 : TEST ("foo(int(" ++ "*" ++ ")(int))")%pstring (Nfunction (Nglobal (Nid "foo")) (signature.plain [Tptr $ Tfunction (FunctionType Tint [Tint])])) := eq_refl.
  Succeed Example _0 : TEST ("foo(int(const *" ++ ")(int))")%pstring (Nfunction (Nglobal (Nid "foo")) (signature.plain [Tptr $ Tconst $ Tfunction (FunctionType Tint [Tint])])) := eq_refl.
  Succeed Example _0 : TEST ("foo(int(" ++ "*" ++ "const)(int))")%pstring (Nfunction (Nglobal (Nid "foo")) (signature.plain [Tptr $ Tfunction (FunctionType Tint [Tint])])) := eq_refl.
  Succeed Example _0 : TEST ("foo(int(C::*" ++ ")(int))")%pstring (Nfunction (Nglobal (Nid "foo")) (signature.plain [Tmember_pointer (Tnamed $ Nglobal (Nid "C")) $ Tfunction (FunctionType Tint [Tint])])) := eq_refl.

  Succeed Example _0 : TEST_type "enum E()" (Tfunction (FunctionType (Tenum (Nglobal (Nid "E"))) [])) := eq_refl.
  Succeed Example _0 : TEST_type "enum NS::E()" (Tfunction (FunctionType (Tenum (Nscoped (Nglobal (Nid "NS")) (Nid "E"))) [])) := eq_refl.

  Succeed Example _0 : TEST "C<'a', '\t'>" (Ninst (Nglobal (Nid "C")) [Avalue (Echar 97 Tchar); Avalue (Echar 9 Tchar)]) := eq_refl.

  Succeed Example _0 : TEST "C<template C>" (Ninst (Nglobal (Nid "C")) [Atemplate (Nglobal (Nid "C"))]) := eq_refl.
  Succeed Example _0 : TEST "C<template C::CC>" (Ninst (Nglobal (Nid "C")) [Atemplate (Nscoped (Nglobal (Nid "C")) (Nid "CC"))]) := eq_refl.

  Succeed Example _0 : TEST_fail "C::~D()" := eq_refl.
  Succeed Example _0 : TEST_fail "C::~C(int)" := eq_refl.
  Succeed Example _0 : TEST "C::~C()" (Nscoped (Nglobal (Nid "C")) Ndtor) := eq_refl.

  Succeed Example _0 : TEST "foo(typename $T)" (Nfunction (Nglobal (Nid "foo")) (signature.plain [Tparam "T"])) := eq_refl.

  Succeed Example _0 : TEST "C::foo() const" (Nfunction (Nscoped (Nglobal (Nid "C")) (Nid "foo")) (signature.qual function_qualifiers.Nc [])) := eq_refl.
  Succeed Example _0 : TEST "C::operator foo() const" (Nfunction (Nscoped (Nglobal (Nid "C")) Nop_conv) (signature.conv function_qualifiers.Nc (Tnamed (Nglobal $ Nid "foo")))) := eq_refl.

  (* The qualifiers before the type belong to the type, and those after the
     parentheses belong to the function. *)
  Succeed Example _0 : TEST "C::operator const int()" (Nfunction (Nscoped (Nglobal (Nid "C")) Nop_conv) (signature.conv function_qualifiers.N (Tconst Tint))) := eq_refl.
  Succeed Example _0 : TEST "C::operator const foo()" (Nfunction (Nscoped (Nglobal (Nid "C")) Nop_conv) (signature.conv function_qualifiers.N (Tconst (Tnamed (Nglobal $ Nid "foo"))))) := eq_refl.
  Succeed Example _0 : TEST "C::operator const foo() volatile" (Nfunction (Nscoped (Nglobal (Nid "C")) Nop_conv) (signature.conv function_qualifiers.Nv (Tconst (Tnamed (Nglobal $ Nid "foo"))))) := eq_refl.
  Succeed Example _0 : TEST "C::operator const foo&() const" (Nfunction (Nscoped (Nglobal (Nid "C")) Nop_conv) (signature.conv function_qualifiers.Nc (Tref (Tconst (Tnamed (Nglobal $ Nid "foo")))))) := eq_refl.
  Succeed Example _0 : TEST "C::operator const volatile ns::foo<int>() const &"
                         (Nfunction (Nscoped (Nglobal (Nid "C")) Nop_conv) (signature.conv function_qualifiers.Ncl (Tqualified QCV (Tnamed (Ninst (Nscoped (Nglobal (Nid "ns")) (Nid "foo")) [Atype Tint]))))) := eq_refl.

  Succeed Example _0 : TEST "std::strong_ordering::operator std::partial_ordering() const"
                 (Nfunction (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "strong_ordering")) Nop_conv) (signature.conv function_qualifiers.Nc (Tnamed (Nscoped (Nglobal (Nid "std")) (Nid "partial_ordering"))))) := eq_refl.

  Succeed Example _0 : TEST "std::operator foo<int>() const"
                         (Nfunction (Nscoped (Nglobal (Nid "std")) Nop_conv) (signature.conv function_qualifiers.Nc (Tnamed (Ninst (Nglobal (Nid "foo")) [Atype Tint])))) := eq_refl.

  (* known issues *)

  (* NOTE: non-standard names *)
  Succeed Example _0 : TEST "Msg::@msg" (Nscoped Msg (Nfirst_decl "msg")) := eq_refl.
  Succeed Example _0 : TEST "Msg::.msg" (Nscoped Msg (Nfirst_child "msg")) := eq_refl.
  Succeed Example _0 : TEST "typename foo" (Ndependent (Tnamed (Nglobal (Nid "foo")))) := eq_refl.
  Succeed Example _0 : TEST "typename foo<int>::type"
                 (Ndependent (Tnamed (Nscoped (Ninst (Nglobal (Nid "foo")) [Atype Tint]) (Nid "type")))) := eq_refl.
  Succeed Example _0 : TEST "::f(#::foo)" (Nfunction (Nglobal (Nid "f")) (signature.plain [Tenum $ Nglobal $ Nid "foo"])) := eq_refl.
  Succeed Example _0 : TEST "Msg<int& &&>" (Ninst (Nglobal (Nid "Msg")) [Atype (Trv_ref (Tref Tint))]) := eq_refl.

  Succeed Example _0 : TEST "Msg<`name>" (Ninst (Nglobal (Nid "Msg")) [Avalue (Eparam "name")]) := eq_refl.

End TESTS.
