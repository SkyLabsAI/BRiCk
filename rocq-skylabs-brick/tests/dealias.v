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
