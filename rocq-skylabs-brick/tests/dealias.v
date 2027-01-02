Require Import skylabs.lang.cpp.parser.plugin.cpp2v.
cpp.prog source prog cpp:{{
  using Under __attribute__((aligned(1))) = unsigned short;
  using Ptr = Under*;
  template<class> struct Box;
  template<> struct Box<unsigned short> { using Member = Under; };
  using Tr = int&;
  using Trr = int&&;
  using Tr_r = Tr&;
  using Tr_rr = Tr&&;
  using Trr_r = Trr&;
  using Trr_rr = Trr&&;
  using cTr = const int&;
  using cTrr = const int&&;
  using cTr_r = cTr&;
  using cTr_rr = cTr&&;
  using cTrr_r = cTrr&;
  using cTrr_rr = cTrr&&;
  using Ci = const int;
  using Const_fn = const int(const int);
  using Mut_fn = int(int);
  // Function pointers use an alias: `rocq dep` reads their usual syntax as the
  // start of a comment, and then ignores the `Require` commands below.
  int k(Const_fn *);
  int k(Mut_fn *);
  struct S;
  using M = int S::*;
  using Const_memptr_fn = const M();
  using Mut_memptr_fn = M();
  int k(Const_memptr_fn *);
  int k(Mut_memptr_fn *);
  template<> struct Box<const int(int)> { char c[1]; };
  template<> struct Box<int(int)> { char c[2]; };
  // Different types in the names of conversion functions: `operator const C()`
  // and `operator C()` are two functions.
  struct C {};
  struct Conv {
    operator const int();
    operator int();
    operator const C();
    operator C();
    operator const C() const;
    operator C() const;
    operator int&();
    operator C *const();
    operator C *();
    operator const M();
    operator M();
  };
}}.

Require Import skylabs.lang.cpp.syntax.dealias.
Require Import skylabs.lang.cpp.cpp.

Notation TEST input output :=
  (eq_refl : trace.runO (resolveValue source input%cpp_name) = Some output%cpp_name).

Succeed Example _1 := TEST "test(int)" "test(int)".
Succeed Example _1 := TEST "test(Tr)" "test(int&)".
Succeed Example _1 := TEST "test(Trr)" "test(int&&)".
Succeed Example _1 := TEST "test(Tr&)" "test(int&)".
Succeed Example _1 := TEST "test(Trr&)" "test(int&)".

Succeed Example _1 := TEST "test(Tr_r)" "test(int&)".
Succeed Example _1 := TEST "test(Tr_rr)" "test(int&)".
Succeed Example _1 := TEST "test(Trr_r)" "test(int&)".

(** Type lookup retains the object's alignment. A name used as a key erases
    it, including when the lookup itself expands another aligned alias. *)
Example aligned_alias_object :
  trace.runO (resolveTN source "Under") = Some (Trealigned 1 Tushort) := eq_refl.
Example aligned_alias_in_class_name :
  trace.runO (resolveT source "Box<Under>") = Some "Box<unsigned short>"%cpp_type := eq_refl.
Example aligned_alias_in_nested_key :
  trace.runO (resolveTN source "Box<Under>::Member") = Some (Trealigned 1 Tushort) := eq_refl.
Example aligned_alias_in_function_name := TEST "test(Box<Under>::Member, Ptr)" "test(unsigned short, unsigned short*)".

Example aligned_alias_in_expr :
  trace.runO (resolveE source (Eglobal "test(Box<Under>::Member)" "Ptr")) =
  Some (Eglobal "test(unsigned short)" (Tptr (Trealigned 1 Tushort))) := eq_refl.
Example aligned_alias_in_stmt :
  trace.runO (resolveS source (Sreturn (Some (Eglobal "test(Under)" "Under")))) =
  Some (Sreturn (Some (Eglobal "test(unsigned short)" (Trealigned 1 Tushort)))) := eq_refl.
Example aligned_alias_in_decl :
  trace.runO (resolveVD source (Dvar "x" "Box<Under>::Member" None)) =
  Some (Dvar "x" (Trealigned 1 Tushort) None) := eq_refl.

(** The qualifiers of a type combine with those of the alias that it names. An
    alias of a reference ignores them ([dcl.ref]). *)
Example const_reference_alias :
  trace.runO (resolveT source "Box<const Tr>") = Some "Box<int&>"%cpp_type := eq_refl.
Example volatile_const_alias := TEST "test(volatile Ci*)" "test(const volatile int*)".

(** A function type keeps the qualifiers of its return type, and drops those of
    its parameters ([dcl.fct]). Thus the two overloads of <<k>> and the two
    specializations of <<Box>> have different names. *)
Definition declared (n : name) : bool :=
  bool_decide (is_Some (source.(symbols) !! n)) || bool_decide (is_Some (source.(types) !! n)).
Example const_return_names_declared :
  forallb declared
    ["k(const int (*)(int))"; "k(int (*)(int))"; "Box<const int(int)>"; "Box<int(int)>"]%cpp_name
  = true := eq_refl.
Example const_return_changes_the_name :
  "k(const int (*)(int))"%cpp_name <> "k(int (*)(int))"%cpp_name /\
  "Box<const int(int)>"%cpp_name <> "Box<int(int)>"%cpp_name.
Proof. split; discriminate. Qed.
Example const_return_in_function_name := TEST "k(const int (*)(int))" "k(const int (*)(int))".
Example no_const_return_in_function_name := TEST "k(int (*)(int))" "k(int (*)(int))".
Example const_param_only := TEST "k(int (*)(Ci))" "k(int (*)(int))".
Example const_return_alias := TEST "k(Ci (*)(Ci))" "k(const int (*)(int))".
Example const_return_function_alias := TEST "k(Const_fn*)" "k(const int (*)(int))".
Example const_reference_return_alias := TEST "k(const Tr (*)(int))" "k(int& (*)(int))".
Example volatile_const_return_alias :=
  TEST "k(volatile Ci (*)(int))" "k(const volatile int (*)(int))".
Example const_return_in_class_name :
  trace.runO (resolveT source "Box<Ci(Ci)>") = Some "Box<const int(int)>"%cpp_type := eq_refl.
Example no_const_return_in_class_name :
  trace.runO (resolveT source "Box<int(Ci)>") = Some "Box<int(int)>"%cpp_type := eq_refl.

(** The same for a function that returns a pointer to member. *)
Notation k_memptr_name ret :=
  (Nfunction (Nglobal (Nid "k")) (signature.plain [Tptr (Tfunction (FunctionType ret []))])).
Notation memptr := (Tmember_pointer (Tnamed (Nglobal (Nid "S"))) Tint).
Example const_memptr_return_names_declared :
  forallb declared [k_memptr_name (Tconst memptr); k_memptr_name memptr] = true := eq_refl.
Example const_memptr_return_alias :
  trace.runO (resolveValue source "k(const M (*)())") = Some (k_memptr_name (Tconst memptr)) := eq_refl.
Example no_const_memptr_return_alias :
  trace.runO (resolveValue source "k(M (*)())") = Some (k_memptr_name memptr) := eq_refl.
(** The type of a conversion function keeps its qualifiers, too: it is the return
    type, not a parameter. *)
Example conversion_names_declared :
  forallb (fun n => bool_decide (is_Some (source.(symbols) !! n)))
    ["Conv::operator const int()"; "Conv::operator int()";
     "Conv::operator const C()"; "Conv::operator C()";
     "Conv::operator const C() const"; "Conv::operator C() const";
     "Conv::operator int&()"; "Conv::operator C*const()"; "Conv::operator C*()";
     "Conv::operator int S::*const()"; "Conv::operator int S::*()"]%cpp_name
  = true := eq_refl.
(** The expected names do not use the notation, because it uses the parser. *)
Notation TEST_CONV input quals ty :=
  (eq_refl : trace.runO (resolveValue source input%cpp_name) =
             Some (Nfunction (Nscoped (Nglobal (Nid "Conv")) Nop_conv) (signature.conv quals ty))).
Notation class_C := (Tnamed (Nglobal (Nid "C"))).
Example const_conversion := TEST_CONV "Conv::operator const int()" function_qualifiers.N (Tconst Tint).
Example no_const_conversion := TEST_CONV "Conv::operator int()" function_qualifiers.N Tint.
Example const_class_conversion :=
  TEST_CONV "Conv::operator const C()" function_qualifiers.N (Tconst class_C).
Example no_const_class_conversion := TEST_CONV "Conv::operator C()" function_qualifiers.N class_C.
Example const_class_const_conversion :=
  TEST_CONV "Conv::operator const C() const" function_qualifiers.Nc (Tconst class_C).
Example no_const_class_const_conversion :=
  TEST_CONV "Conv::operator C() const" function_qualifiers.Nc class_C.
Example const_pointer_conversion :=
  TEST_CONV "Conv::operator C*const()" function_qualifiers.N (Tconst (Tptr class_C)).
Example const_conversion_alias :=
  TEST_CONV "Conv::operator Ci()" function_qualifiers.N (Tconst Tint).
Example const_reference_conversion_alias :=
  TEST_CONV "Conv::operator const Tr()" function_qualifiers.N (Tref Tint).
Example const_memptr_conversion_alias :=
  TEST_CONV "Conv::operator const M()" function_qualifiers.N (Tconst memptr).
