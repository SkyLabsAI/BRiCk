(*
 * Copyright (c) 2024 BlueRock Security, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)

Require Import skylabs.lang.cpp.syntax.prelude.
Require Import skylabs.lang.cpp.syntax.core.
Require Import skylabs.lang.cpp.syntax.name_notation.parser.
Require Import skylabs.lang.cpp.syntax.name_notation.printer.
Require Import skylabs.lang.cpp.syntax.name_notation.test_cases.

Require Import skylabs.lang.cpp.syntax.name_notation.
Require Import skylabs.lang.cpp.syntax.translation_unit.
Require Import skylabs.lang.cpp.parser.name.
Require Import skylabs.lang.cpp.syntax.untemp.
Require skylabs.lang.cpp.syntax.mtraverse.

Module Type TEST.
  Record RESULT (IN OUT : Set) : Set :=
  { input : IN ; expected : OUT ; observed : OUT }.

  Definition print_parse (nm : name) (str : PrimString.string) : list (RESULT _ _) :=
    let result : option _ := print_name nm in
    if bool_decide (result = Some str) then nil
    else {| input := nm ; expected := Some str ; observed := result |} :: nil.

  Definition parse_print (nm : name) (str : PrimString.string) : list (RESULT _ _) :=
    let result : option name := parse_name str in
    if bool_decide (result = Some nm) then nil
    else {| input := str ; expected := Some nm ; observed := result |} :: nil.

  Example TEST_print_parse : List.concat ((fun '(b,a) => print_parse a b) <$> canonical) = [].
  Proof. vm_compute. reflexivity. Qed.

  Example TEST_parse_print : List.concat ((fun '(b,a) => parse_print a b) <$> (canonical ++ parse_only)) = [].
  Proof. vm_compute. reflexivity. Qed.

  Example TEST_keyed_type :
    parse_type "Tag<void (*)()>{3TagIPDoFvvEE}"%pstring = Some (Tnamed keyed_tag).
  Proof. vm_compute. reflexivity. Qed.

  Example TEST_pack_expansion :
    parse_type "$0&..."%pstring = Some (Tpack_expansion (Tref (Tparam "0"))).
  Proof. vm_compute. reflexivity. Qed.

  Example TEST_rejected : (parse_name <$> rejected) = repeat None (length rejected).
  Proof. vm_compute. reflexivity. Qed.

  (* The type notation is implemented by this parser, so use constructors here
     to check array dimensions and binding independently of that notation. *)
  Example TEST_array_type : parse_type "int[3][4]"%pstring = Some (Tarray (Tarray Tint 4) 3).
  Proof. vm_compute. reflexivity. Qed.

  Example TEST_array_type_print : print_type (Tarray (Tarray Tint 4) 3) = Some "int[3][4]"%pstring.
  Proof. vm_compute. reflexivity. Qed.

  Example TEST_uint_array_type :
    parse_type "unsigned int[5][10]"%pstring = Some (Tarray (Tarray Tuint 10) 5).
  Proof. vm_compute. reflexivity. Qed.

  Example TEST_uint_array_type_print :
    print_type (Tarray (Tarray Tuint 10) 5) = Some "unsigned int[5][10]"%pstring.
  Proof. vm_compute. reflexivity. Qed.

  Example TEST_uint_array_type_print_transposed :
    print_type (Tarray (Tarray Tuint 5) 10) = Some "unsigned int[10][5]"%pstring.
  Proof. vm_compute. reflexivity. Qed.

  (* The outer array contains two zero-length arrays, not the converse. *)
  Example TEST_zero_stride_array_type :
    parse_type "unsigned char[2][0]"%pstring = Some (Tarray (Tarray Tuchar 0) 2).
  Proof. vm_compute. reflexivity. Qed.

  Example TEST_zero_stride_array_type_print :
    print_type (Tarray (Tarray Tuchar 0) 2) = Some "unsigned char[2][0]"%pstring.
  Proof. vm_compute. reflexivity. Qed.

  Example TEST_array_types_parse :
    (parse_type <$> (fst <$> array_types)) = (Some <$> (snd <$> array_types)).
  Proof. vm_compute. reflexivity. Qed.

  Example TEST_array_types_print :
    (print_type <$> (snd <$> array_types)) = (Some <$> (fst <$> array_types)).
  Proof. vm_compute. reflexivity. Qed.

  Example TEST_array_types_rejected :
    (parse_type <$> rejected_array_types) = repeat None (length rejected_array_types).
  Proof. vm_compute. reflexivity. Qed.

  (* Do not emit invalid inner omitted bounds, even through qualifiers. *)
  Example TEST_inner_incomplete_array_print_rejected :
    print_type (Tincomplete_array (Tincomplete_array (Tarray Tint 4))) = None /\
    print_type (Tarray (Tconst (Tincomplete_array Tint)) 2) = None.
  Proof. vm_compute. split; reflexivity. Qed.
End TEST.

Module Type TEST_signature.
  Import ParserName.
  #[local] Open Scope pstring_scope.

  Example fn : Nfunction (Nscoped (Nglobal (Nid "C")) Nctor)
      function_qualifiers.N Ar_Definite [Tconst Tint] = "C::C(int)"%cpp_name := eq_refl.
  Example conv : Nconversion (Nscoped (Nglobal (Nid "C")) Nop_conv)
      function_qualifiers.Nc (Tconst Tint) = "C::operator const int() const"%cpp_name := eq_refl.
  Definition swap_name : name :=
    Ninst (Ntemplate_fn (Nglobal (Nid "swap")) function_qualifiers.N Ar_Definite
      [Tref (Tparam "0"); Tref (Tparam "0")] (Some Tvoid) [Ktype]) [Atype Tint].
  Example swap : swap_name = "template <class> swap<int>($0&, $0&) -> void"%cpp_name := eq_refl.
  Example dep : is_dependentN swap_name = false := eq_refl.
  Example untemp : trace.runO (untempN swap_name) = Some swap_name := eq_refl.
  Example traverse_numbered :
    let n := "template <class, int> f($0, A<`1>) -> $0"%cpp_name in
    trace.runO (mtraverse.MTraverse.traverseN untemp.internal.handle_type
      untemp.internal.handle_expr n) = Some n := eq_refl.
  Example dep_scope : is_dependentN "template <class> C<$T>::f<int>($0) -> $T"%cpp_name = true := eq_refl.
  Example pack : is_dependentT (Tpack_expansion Tint) = true := eq_refl.
  Example keyed : has_unsupportedN (Nkeyed (Nunsupported "x") "key") = false := eq_refl.
  Example unsupported_kind :
    has_unsupportedN (Ntemplate_fn (Nglobal (Nid "f")) function_qualifiers.N
      Ar_Definite [] (Some Tvoid) [Ktemplate [Kpack (Kvalue (Tunsupported "t"))]]) = true := eq_refl.
  Example sub :
    template_alias.subst_name
      [("0", Atype Tbool); ("1", Avalue (Eint 2 Tint)); ("2", Atemplate (Nglobal (Nid "Y")));
       ("T", Atype (Tconst Tint))]
      "template <class, int, template <class> class, $T> C<$T>::f($0, A<`1, template $2>, $T) -> $T"%cpp_name =
      "template <class, int, template <class> class, const int> C<const int>::f($0, A<`1, template $2>, int) -> const int"%cpp_name.
  Proof. vm_compute. reflexivity. Qed.
End TEST_signature.
