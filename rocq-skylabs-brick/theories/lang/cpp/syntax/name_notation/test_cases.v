(*
 * Copyright (c) 2024 BlueRock Security, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)

Require Import skylabs.lang.cpp.syntax.prelude.
Require Import skylabs.lang.cpp.syntax.core.

(* Constructor terms give expectations independent of the parser. *)
Definition keyed_tag : name :=
  Nkeyed (Ninst (Nglobal (Nid "Tag")) [Atype (Tptr (Tfunction (FunctionType Tvoid [])))])
    "3TagIPDoFvvEE".

(* Each pair tests both parsing and printing. *)
Definition canonical : list (PrimString.string * name) :=
  let Msg : name := Nglobal $ Nid "Msg" in
  let f := Nglobal (Nid "f") in
  let q := function_qualifiers.N in
  [ ("f(...)", Nfunction f (Signature [] Ar_Variadic q SigPlain))
  ; ("extern ""C"" f::L", Nscoped (Nfunction f (Signature [] Ar_Definite q SigC)) (Nid "L"))
  ; ("f()::L'0", Nscoped (Nfunction f (signature.plain [])) (Nid "L'0"))
  ; ("@0::<ctor>()", Nfunction (Nscoped (Nglobal (Nanon 0)) Nctor) (signature.plain []))
  ; ("@0::<dtor>", Nscoped (Nglobal (Nanon 0)) Ndtor)
  ; ("template <class> f($0) -> auto",
      Nfunction f (Signature [Tparam "0"] Ar_Definite q (SigTemplate (Some Tauto) [Ktype])))
  ; ("f<template $C, template C>", Ninst f [Atemplate_param "C"; Atemplate (Nglobal (Nid "C"))])
  ; ("f(const typename $T::type*)", Nfunction f (signature.plain
        [Tptr (Tconst (Tnamed (Nscoped (Ndependent (Tparam "T")) (Nid "type"))))]))
  ; ("f(const typename $A::rebind<$T>::other&)", Nfunction f (signature.plain
        [Tref (Tconst (Tnamed (Nscoped (Ninst (Nscoped (Ndependent (Tparam "A"))
          (Nid "rebind")) [Atype (Tparam "T")]) (Nid "other"))))]))
  ; ("f<(int*)nullptr, (int Msg::*)nullptr, nullptr>", Ninst f
        [Avalue (Ecast (Cnull2ptr (Tptr Tint)) Enull);
         Avalue (Ecast (Cnull2memberptr (Tmember_pointer (Tnamed Msg) Tint)) Enull);
         Avalue Enull])
  ; ("H<int, (Pol)2>", Ninst (Nglobal (Nid "H"))
        [Atype Tint; Avalue (Eint 2 (Tenum (Nglobal (Nid "Pol"))))])
  ; ("f<(short)-1, (char)97, (unsigned short)2, (int128_t)3>", Ninst f
        (Avalue <$> [Eint (-1) Tshort; Eint 97 Tchar; Eint 2 Tushort; Eint 3 Tint128_t]))
  ; ("f<'a', u8'\xff', u'\x1234', U'\x1f600', L'\x0'>", Ninst f
        (Avalue <$> [Echar 97 Tchar; Echar 255 Tchar8; Echar 4660 Tchar16;
                     Echar 128512 Tchar32; Echar 0 Twchar]))
  ; ("f<(unsigned char)'a', (signed char)'b'>",
      Ninst f [Avalue (Echar 97 Tuchar); Avalue (Echar 98 Tschar)])
  ; ("template <class> operator< <int>($0, $0) -> bool",
      Ninst (Nfunction (Nglobal (Nop OOLess)) (Signature [Tparam "0"; Tparam "0"]
        Ar_Definite q (SigTemplate (Some Tbool) [Ktype]))) [Atype Tint])
  ; ("f<(bool)Msg::value, (bool)Msg::test()>", Ninst f
        [Avalue (Ecast (Cdependent Tbool) (Eunresolved_global (Nscoped Msg (Nid "value"))));
         Avalue (Ecast (Cdependent Tbool) (Eunresolved_call (Nscoped Msg (Nid "test")) []))])
  ; ("f<(bool)(!Msg::value || test())>", Ninst f
        [Avalue (Ecast (Cdependent Tbool) (Eunresolved_binop Ror
          (Eunresolved_unop (Runop Unot) (Eunresolved_global (Nscoped Msg (Nid "value"))))
          (Eunresolved_call (Nglobal (Nid "test")) [])))])
  ; ("f(decltype((Msg::test(0, {}))))", Nfunction f (signature.plain
        [Tdecltype (Eunresolved_call (Nscoped Msg (Nid "test")) [Eint 0 Tint; Eunresolved_initlist None []])]))
  ; ("(anonymous namespace)::h((anonymous namespace)::It&)",
      Nfunction (Nscoped (Nglobal Nanonymous) (Nid "h"))
        (signature.plain [Tref (Tnamed (Nscoped (Nglobal Nanonymous) (Nid "It")))]))
  ; let it := Tnamed (Nscoped (Nglobal Nanonymous) (Nid "It")) in
    ("f((anonymous namespace)::It, const (anonymous namespace)::It&)",
      Nfunction f (signature.plain [it; Tref (Tconst it)]))
  ; ("template <class> f<$x:auto>($0) -> Msg<$0> {requires { x; }}",
      Nkeyed (Ninst (Nfunction f (Signature [Tparam "0"] Ar_Definite q
        (SigTemplate (Some (Tnamed (Ninst Msg [Atype (Tparam "0")]))) [Ktype])))
        [Atype (Tparam "x:auto")]) "requires { x; }")
  ; ("n::[a.cpp]s(int)", Nfunction (Nscoped (Nglobal (Nid "n")) (Nstatic "a.cpp" (Nid "s")))
        (signature.plain [Tint]))
  ; ("n::[a.cpp]n()", Nfunction (Nscoped (Nglobal (Nid "n")) (Nstatic "a.cpp" (Nid "n")))
        (signature.plain []))
  ; ("[a.cpp](anonymous namespace)::g()",
      Nfunction (Nscoped (Nglobal (Nstatic "a.cpp" Nanonymous)) (Nid "g")) (signature.plain []))
  ; ("f(int, ...)", Nfunction f (Signature [Tint] Ar_Variadic q SigPlain))
  ; ("template <class> std::swap<int>($0&, $0&) -> void",
      Ninst (Nfunction (Nscoped (Nglobal (Nid "std")) (Nid "swap"))
        (Signature [Tref (Tparam "0"); Tref (Tparam "0")] Ar_Definite q
          (SigTemplate (Some Tvoid) [Ktype]))) [Atype Tint])
  ; ("template <class, int, template <class> class, class...> f($0, A<`1, template $2>, $3&&...) -> const $0",
      Nfunction f (Signature
        [Tparam "0"; Tnamed (Ninst (Nglobal (Nid "A")) [Avalue (Eparam "1"); Atemplate_param "2"]);
         Tpack_expansion (Trv_ref (Tparam "3"))]
        Ar_Definite q (SigTemplate (Some (Tconst (Tparam "0")))
          [Ktype; Kvalue Tint; Ktemplate [Ktype]; Kpack Ktype])))
  ; ("template <template <class> class> f(typename $0<int>) -> void",
      Nfunction f (Signature [Tparam_inst "0" [Atype Tint]] Ar_Definite q
        (SigTemplate (Some Tvoid) [Ktemplate [Ktype]])))
  ; ("template <int..., template <class...> class...> f() -> void",
      Nfunction f (Signature [] Ar_Definite q (SigTemplate (Some Tvoid)
        [Kpack (Kvalue Tint); Kpack (Ktemplate [Kpack Ktype])])))
  ; ("template <class> Msg::Msg<int>($0)", Ninst (Nfunction (Nscoped Msg Nctor)
        (Signature [Tparam "0"] Ar_Definite q (SigTemplate None [Ktype]))) [Atype Tint])
  ; ("template <class> Msg::operator<int>() const -> const $0",
      Ninst (Nfunction (Nscoped Msg Nop_conv)
        (Signature [] Ar_Definite function_qualifiers.Nc
          (SigTemplate (Some (Tconst (Tparam "0"))) [Ktype]))) [Atype Tint])
  ; ("(template <class> f<int>($0) -> void)::L",
      Nscoped (Ninst (Nfunction f (Signature [Tparam "0"] Ar_Definite q
        (SigTemplate (Some Tvoid) [Ktype]))) [Atype Tint]) (Nid "L"))
  ; ("f(void(*)()){_Z1fPDoFvvE}",
      Nkeyed (Nfunction f (signature.plain [Tptr (Tfunction (FunctionType Tvoid []))])) "_Z1fPDoFvvE")
  ; ("template <class> f<int>($0) -> decltype(?){_Z1fIiEDTplfp_Li1EET_}",
      Nkeyed (Ninst (Nfunction f (Signature [Tparam "0"] Ar_Definite q
        (SigTemplate (Some (Texprtype (Eunsupported "expression" Tauto))) [Ktype])))
        [Atype Tint]) "_Z1fIiEDTplfp_Li1EET_")
  ; ("Tag<void(*)()>{3TagIPDoFvvEE}::m(int)",
      Nfunction (Nscoped keyed_tag (Nid "m")) (signature.plain [Tint]))
  ; ("f(Tag<void(*)()>{3TagIPDoFvvEE})", Nfunction f (signature.plain [Tnamed keyed_tag]))
  ; ("Msg{3Msg}::Msg()", Nfunction (Nscoped (Nkeyed Msg "3Msg") Nctor) (signature.plain []))
  ; ("f(int)::L", Nscoped (Nfunction f (signature.plain [Tint])) (Nid "L"))
  ; ("Msg", Msg)
  ; ("(anonymous namespace)::Msg", Nscoped (Nglobal Nanonymous) (Nid "Msg"))
  ; ("Msg::(anonymous namespace)", Nscoped Msg Nanonymous)
  ; ("Msg::(anonymous namespace)::id", Nscoped (Nscoped Msg Nanonymous) (Nid "id"))
  ; let targs := Avalue <$> [Eint 1 Tulong;
                              Eint (-2) Tlong;
                              Eint 3 Tulonglong;
                              Eint (-4) Tlonglong;
                              Eint 5 Tuint;
                              Eint 6 Tint] in
    ("Msg<1ul, -2l, 3ull, -4ll, 5u, 6>::Msg()", (Nfunction (Nscoped (Ninst Msg targs) Nctor) (signature.plain [])))
  ; let targs := Atype <$> [Tulong;
                            Tlong;
                            Tulonglong;
                            Tlonglong;
                            Tuint; Tint] in
    ("Msg<unsigned long, long, unsigned long long, long long, unsigned int, int>::Msg()", (Nfunction (Nscoped (Ninst Msg targs) Nctor) (signature.plain [])))
  ; ("[]@0", Nglobal (Nstatic "" (Nanon 0)))
  ; ("N::[]@0", Nscoped (Nglobal (Nid "N")) (Nstatic "" (Nanon 0)))
  ; ("N::[a.cpp]@1", Nscoped (Nglobal (Nid "N")) (Nstatic "a.cpp" (Nanon 1)))
  ; ("Msg::@0", (Nscoped Msg (Nanon 0)))
  ; ("Msg::Msg()", (Nfunction (Nscoped Msg Nctor) (signature.plain [])))
  ; ("Msg::~Msg()", (Nscoped Msg Ndtor))
  ; ("Msg::Msg(int)", (Nfunction (Nscoped Msg Nctor) (signature.plain [Tint])) )
  ; ("Msg::Msg(long)", (Nfunction (Nscoped Msg Nctor) (signature.plain [Tlong])) )
  ; ("Msg::operator=(const Msg&)", (Nfunction (Nscoped Msg (Nop OOEqual)) (signature.plain [Tref (Tconst (Tnamed $ Nglobal (Nid "Msg")))])) )
  ; ("Msg::operator<(const Msg&)", (Nfunction (Nscoped Msg (Nop OOLess)) (signature.plain [Tref (Tconst (Tnamed $ Nglobal (Nid "Msg")))])) )
  ; ("Msg::operator>(const Msg&)", (Nfunction (Nscoped Msg (Nop OOGreater)) (signature.plain [Tref (Tconst (Tnamed $ Nglobal (Nid "Msg")))])) )
  ; ("Msg::operator==(const Msg&)", (Nfunction (Nscoped Msg (Nop OOEqualEqual)) (signature.plain [Tref (Tconst (Tnamed $ Nglobal (Nid "Msg")))])) )
  ; ("Msg::operator!=(const Msg&)", (Nfunction (Nscoped Msg (Nop OOExclaimEqual)) (signature.plain [Tref (Tconst (Tnamed $ Nglobal (Nid "Msg")))])) )
  ; ("Msg::operator<=(const Msg&)", (Nfunction (Nscoped Msg (Nop OOLessEqual)) (signature.plain [Tref (Tconst (Tnamed $ Nglobal (Nid "Msg")))])) )
  ; ("Msg::operator>=(const Msg&)", (Nfunction (Nscoped Msg (Nop OOGreaterEqual)) (signature.plain [Tref (Tconst (Tnamed $ Nglobal (Nid "Msg")))])) )
  ; ("Msg::operator>>=(const Msg&)", (Nfunction (Nscoped Msg (Nop OOGreaterGreaterEqual)) (signature.plain [Tref (Tconst (Tnamed $ Nglobal (Nid "Msg")))])) )
  ; ("Msg::operator<<=(const Msg&)", (Nfunction (Nscoped Msg (Nop OOLessLessEqual)) (signature.plain [Tref (Tconst (Tnamed $ Nglobal (Nid "Msg")))])) )
  ; ("Msg::operator+=(const Msg&)", (Nfunction (Nscoped Msg (Nop OOPlusEqual)) (signature.plain [Tref (Tconst (Tnamed $ Nglobal (Nid "Msg")))])) )
  ; ("Msg::operator-=(const Msg&)", (Nfunction (Nscoped Msg (Nop OOMinusEqual)) (signature.plain [Tref (Tconst (Tnamed $ Nglobal (Nid "Msg")))])) )
  ; ("Msg::operator*=(const Msg&)", (Nfunction (Nscoped Msg (Nop OOStarEqual)) (signature.plain [Tref (Tconst (Tnamed $ Nglobal (Nid "Msg")))])) )
  ; ("Msg::operator/=(const Msg&)", (Nfunction (Nscoped Msg (Nop OOSlashEqual)) (signature.plain [Tref (Tconst (Tnamed $ Nglobal (Nid "Msg")))])) )
  ; ("Msg::operator%=(const Msg&)", (Nfunction (Nscoped Msg (Nop OOPercentEqual)) (signature.plain [Tref (Tconst (Tnamed $ Nglobal (Nid "Msg")))])) )
  ; ("Msg::operator|=(const Msg&)", (Nfunction (Nscoped Msg (Nop OOPipeEqual)) (signature.plain [Tref (Tconst (Tnamed $ Nglobal (Nid "Msg")))])) )
  ; ("Msg::operator&=(const Msg&)", (Nfunction (Nscoped Msg (Nop OOAmpEqual)) (signature.plain [Tref (Tconst (Tnamed $ Nglobal (Nid "Msg")))])) )
  ; ("Msg::operator^=(const Msg&)", (Nfunction (Nscoped Msg (Nop OOCaretEqual)) (signature.plain [Tref (Tconst (Tnamed $ Nglobal (Nid "Msg")))])) )

  ; ("Msg::operator=(const Msg&&)", (Nfunction (Nscoped Msg (Nop OOEqual)) (signature.plain [Trv_ref (Tconst (Tnamed $ Nglobal (Nid "Msg")))])) )
  ; ("Msg::operator new()", (Nfunction (Nscoped Msg (Nop (OONew false))) (signature.plain [])) )
  ; ("Msg::operator new[]()", (Nfunction (Nscoped Msg (Nop (OONew true))) (signature.plain [])) )
  ; ("Msg::operator delete[]()", (Nfunction (Nscoped Msg (Nop (OODelete true))) (signature.plain [])) )
  ; ("Msg::operator int()", (Nfunction (Nscoped Msg Nop_conv) (signature.conv function_qualifiers.N Tint)) )
  ; ("Msg::operator const int()", (Nfunction (Nscoped Msg Nop_conv) (signature.conv function_qualifiers.N (Tconst Tint))) )
  ; ("Msg::operator const Msg()", (Nfunction (Nscoped Msg Nop_conv) (signature.conv function_qualifiers.N (Tconst (Tnamed Msg)))) )
  ; ("Msg::operator const Msg() const", (Nfunction (Nscoped Msg Nop_conv) (signature.conv function_qualifiers.Nc (Tconst (Tnamed Msg)))) )
  ; ("Msg::operator Msg() const", (Nfunction (Nscoped Msg Nop_conv) (signature.conv function_qualifiers.Nc (Tnamed Msg))) )
  ; ("Msg::operator enum E() const", (Nfunction (Nscoped Msg Nop_conv) (signature.conv function_qualifiers.Nc (Tenum (Nglobal (Nid "E"))))) )
  ; ("Msg::operator const enum E() const", (Nfunction (Nscoped Msg Nop_conv) (signature.conv function_qualifiers.Nc (Tconst (Tenum (Nglobal (Nid "E")))))) )
  ; ("Msg::operator const int<int>() const", (Ninst (Nfunction (Nscoped Msg Nop_conv) (signature.conv function_qualifiers.Nc (Tconst Tint))) [Atype Tint]) )
  ; ("Msg::operator Msg*<Msg>()", (Ninst (Nfunction (Nscoped Msg Nop_conv) (signature.conv function_qualifiers.N (Tptr (Tnamed Msg)))) [Atype (Tnamed Msg)]) )
  ; ("Msg::operator Msg* const()", (Nfunction (Nscoped Msg Nop_conv) (signature.conv function_qualifiers.N (Tconst (Tptr (Tnamed Msg))))) )
  ; ("foo_client(int(&)[2], const int*, bool*, int**, char*)", (Nfunction (Nglobal (Nid "foo_client")) (signature.plain [Tref (Tarray Tint 2); Tptr (Tconst Tint); Tptr Tbool; Tptr (Tptr Tint); Tptr Tchar])) )
  ; ("f(int(&)[3])", Nfunction (Nglobal (Nid "f")) (signature.plain [Tref (Tarray Tint 3)]))
  ; ("f(Msg(&)[3])", Nfunction (Nglobal (Nid "f")) (signature.plain [Tref (Tarray (Tnamed Msg) 3)]))
  ; ("f(int(&&)[3])", Nfunction (Nglobal (Nid "f")) (signature.plain [Trv_ref (Tarray Tint 3)]))
  ; ("f(int(*)[][3][4])", Nfunction (Nglobal (Nid "f")) (signature.plain [Tptr (Tincomplete_array (Tarray (Tarray Tint 4) 3))]))
  ; ("f(int(*)[2][3][4])", Nfunction (Nglobal (Nid "f")) (signature.plain [Tptr (Tarray (Tarray (Tarray Tint 4) 3) 2)]))
  ; ("f(int(*)[3])", Nfunction (Nglobal (Nid "f")) (signature.plain [Tptr (Tarray Tint 3)]))
  ; ("f(int(&)[3][4])", Nfunction (Nglobal (Nid "f")) (signature.plain [Tref (Tarray (Tarray Tint 4) 3)]))
  ; ("f(int*(&)[3])", Nfunction (Nglobal (Nid "f")) (signature.plain [Tref (Tarray (Tptr Tint) 3)]))
  ; ("f(const int(&)[3])", Nfunction (Nglobal (Nid "f")) (signature.plain [Tref (Tarray (Tconst Tint) 3)]))
  ; ("f(int(&)[])", Nfunction (Nglobal (Nid "f")) (signature.plain [Tref (Tincomplete_array Tint)]))
  ; ("f(int(* const&)[3])", Nfunction (Nglobal (Nid "f")) (signature.plain [Tref (Tconst (Tptr (Tarray Tint 3)))]))
  ; ("f(int Msg::* const&)", Nfunction (Nglobal (Nid "f")) (signature.plain [Tref (Tconst (Tmember_pointer (Tnamed Msg) Tint))]))
  ; ("f(const int Msg::*&)", Nfunction (Nglobal (Nid "f")) (signature.plain [Tref (Tmember_pointer (Tnamed Msg) (Tconst Tint))]))
  ; ("f(int( Msg::* const&)(int))", Nfunction (Nglobal (Nid "f")) (signature.plain [Tref (Tconst (Tmember_pointer (Tnamed Msg) (Tfunction (FunctionType Tint [Tint]))))]))
  ; ("f(int(&)(int))", Nfunction (Nglobal (Nid "f")) (signature.plain [Tref (Tfunction (FunctionType Tint [Tint]))]))
  ; ("f(int(*(&)[3])(int))", Nfunction (Nglobal (Nid "f")) (signature.plain [Tref (Tarray (Tptr (Tfunction (FunctionType Tint [Tint]))) 3)]))
  ; ("DlistInternal::iterator::operator!=(const DlistInternal::iterator&) const",
                 (Nfunction (Nscoped (Nscoped (Nglobal (Nid "DlistInternal")) (Nid "iterator")) (Nop OOExclaimEqual)) (signature.qual function_qualifiers.Nc [Tref (Tqualified QC (Tnamed (Nscoped (Nglobal (Nid "DlistInternal")) (Nid "iterator"))))])))
  ; ("intrusive::List_internal::iterator::iterator(intrusive::List_internal::Node*)",
                 (Nfunction (Nscoped (Nscoped (Nscoped (Nglobal (Nid "intrusive")) (Nid "List_internal")) (Nid "iterator")) Nctor) (signature.plain [Tptr (Tnamed (Nscoped (Nscoped (Nglobal (Nid "intrusive")) (Nid "List_internal")) (Nid "Node")))])))
  ; ("integral", (Nglobal $ Nid "integral") )
  ; ("f<int>(int, int)", (Ninst (Nfunction (Nglobal (Nid "f")) (signature.plain [Tint; Tint])) [Atype Tint]) )
  ; ("f<int>(enum @1, enum en)", (Ninst (Nfunction (Nglobal (Nid "f")) (signature.plain [Tenum (Nglobal (Nanon 1)); Tenum (Nglobal (Nid "en"))])) [Atype Tint]))
  ; ("submit(unsigned long, std::function<void()>)",
      Nfunction (Nglobal (Nid "submit")) (signature.plain [Tnum int_rank.Ilong Unsigned; Tnamed (Ninst (Nscoped (Nglobal (Nid "std")) (Nid "function")) [Atype (Tfunction (FunctionType Tvoid []))])]))
  ; ("submit(unsigned long, std::function<void(long, int, ...)>)",
      (Nfunction (Nglobal (Nid "submit")) (signature.plain [Tnum int_rank.Ilong Unsigned; Tnamed (Ninst (Nscoped (Nglobal (Nid "std")) (Nid "function")) [Atype (Tfunction (FunctionType (ft_arity:=Ar_Variadic) Tvoid [Tlong; Tint]))])])))
  ; ("C<1, 0>", (Ninst (Nglobal (Nid "C")) [Avalue (Eint 1 Tint); Avalue (Eint 0 Tint)]) )
  ; ("C<1b, 0b>", (Ninst (Nglobal (Nid "C")) [Avalue (Eint 1 Tbool); Avalue (Eint 0 Tbool)]) )
    (* this is not actually valid C++ syntax but it is necessary in order to parse names without context *)
  ; ("C<1, ...<int, long>>", Ninst (Nglobal (Nid "C")) [Avalue (Eint 1 Tint); Apack [Atype Tint; Atype Tlong]])
  ; ("C<template CC>", Ninst (Nglobal (Nid "C")) [Atemplate (Nglobal (Nid "CC"))])
  ; ("C<template CC::foo, int>", Ninst (Nglobal (Nid "C")) [Atemplate (Nscoped (Nglobal (Nid "CC")) (Nid "foo")); Atype Tint])
  ; ("foo($T)", Nfunction (Nglobal (Nid "foo")) (signature.plain [Tparam "T"]))
  ; ("foo(typename $T::nested)", Nfunction (Nglobal (Nid "foo")) (signature.plain [Tnamed (Nscoped (Ndependent (Tparam "T")) (Nid "nested"))]))
  ]%pstring.

(* Alternative spellings test parsing only. *)
Definition parse_only : list (PrimString.string * name) :=
  let Msg : name := Nglobal $ Nid "Msg" in
  [ ("f(void (*)()){_Z1fPDoFvvE}",
      Nkeyed (Nfunction (Nglobal (Nid "f")) (signature.plain [Tptr (Tfunction (FunctionType Tvoid []))]))
        "_Z1fPDoFvvE")
  ; ("Tag<void (*)()>{3TagIPDoFvvEE}::m(int)", Nfunction (Nscoped keyed_tag (Nid "m")) (signature.plain [Tint]))
  ; ("::Msg", Msg)
  ; ("Msg::operator   delete()", (Nfunction (Nscoped Msg (Nop (OODelete false))) (signature.plain [])) )
  ; ("span<const int, 1ul>::span(const int*, unsigned long)",
        (Nfunction (Nscoped (Ninst (Nglobal (Nid "span")) [Atype (Tqualified QC Tint);
                                                Avalue (Eint 1 Tulong)]) Nctor) (signature.plain [Tptr (Tqualified QC Tint); Tulong])))
  ; ("foo_client(int (&) [2], const int*, bool*, int**, char*)", (Nfunction (Nglobal (Nid "foo_client")) (signature.plain [Tref (Tarray Tint 2); Tptr (Tconst Tint); Tptr Tbool; Tptr (Tptr Tint); Tptr Tchar])) )
  ; ("f(int (&) [3])", Nfunction (Nglobal (Nid "f")) (signature.plain [Tref (Tarray Tint 3)]))
  ; ("f(int*[3])", Nfunction (Nglobal (Nid "f")) (signature.plain [Tptr (Tptr Tint)]))
  ; ("f(int[2][3][4])", Nfunction (Nglobal (Nid "f")) (signature.plain [Tptr (Tarray (Tarray Tint 4) 3)]))
  ; ("f(int[][3][4])", Nfunction (Nglobal (Nid "f")) (signature.plain [Tptr (Tarray (Tarray Tint 4) 3)]))
  ; ("f(int[3][4])", Nfunction (Nglobal (Nid "f")) (signature.plain [Tptr (Tarray Tint 4)]))
  ]%pstring.

Definition rejected : list PrimString.string :=
  ["f(int[3]&)"; "f(int[3]&&)"; "f(int[3]*)";
   "f(int[][][4])"; "f(int(*)[][][4])"; "f(int(&)[][][4])";
   "f(int[][3]&)"; "f(int(&)[3]&)"; "f(int(&)[3]*)"]%pstring.

(* These constructor expectations check dimensions and binding independently
   of the type notation, which uses the parser under test. *)
Definition array_types : list (PrimString.string * type) :=
  [ ("int[2][3][4]", Tarray (Tarray (Tarray Tint 4) 3) 2)
  ; ("int[][3][4]", Tincomplete_array (Tarray (Tarray Tint 4) 3))
  ; ("int(*)[2][3][4]", Tptr (Tarray (Tarray (Tarray Tint 4) 3) 2))
  ; ("int(*)[][3][4]", Tptr (Tincomplete_array (Tarray (Tarray Tint 4) 3)))
  ; ("int(&)[2][3][4]", Tref (Tarray (Tarray (Tarray Tint 4) 3) 2))
  ; ("int(&)[][3][4]", Tref (Tincomplete_array (Tarray (Tarray Tint 4) 3)))
  ; ("int*[][3][4]", Tincomplete_array (Tarray (Tarray (Tptr Tint) 4) 3))
  ; ("int(*[2])[3][4]", Tarray (Tptr (Tarray (Tarray Tint 4) 3)) 2)
  ; ("int(*)[]", Tptr (Tincomplete_array Tint))
  ; ("int(*[2])[]", Tarray (Tptr (Tincomplete_array Tint)) 2)
  ; ("int(*[][3])[4]", Tincomplete_array (Tarray (Tptr (Tarray Tint 4)) 3))
  ; ("int(* const)[]", Tconst (Tptr (Tincomplete_array Tint)))
  ; ("const int(*[2])[]", Tarray (Tptr (Tincomplete_array (Tconst Tint))) 2)
  ]%pstring.

Definition rejected_array_types : list PrimString.string :=
  [ "int[][][4]"; "int[2][][4]"; "int[2][3][]"
  ; "int(*)[][][4]"; "int(&)[][][4]"; "int(*[2])[][4][]"
  ; "const int[2][]"; "int[2][3]*"; "int[2][3]&"
  ]%pstring.
