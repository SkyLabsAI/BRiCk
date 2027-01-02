cpp2v prints a use of an object typedef with an alignment attribute as
Trealigned of its underlying type when the alignments differ, and prints the
typedef's declaration at the same type. Where Clang's alignof of a type
differs from that of the type without its alignment attributes, cpp2v prints
Clang's constant instead of an alignof expression; this also covers reference
types and GNU alignof of a variable.

  $ check_cpp2v test.cpp
  cpp2v -v -check-types -o test_17_cpp.v test.cpp -- -std=c++17 2>&1 | sed 's/^ *[0-9]* | //'
  $TESTCASE_ROOT/test.cpp:14:32: warning: 'alignof' applied to an expression is a GNU extension
  unsigned long a_var() { return alignof(v); } // GNU extension
                                 ^
  $TESTCASE_ROOT/test.cpp:57:5: warning: passing 1-byte aligned argument to 4-byte aligned parameter 'this' of 'S2' may result in an unaligned pointer access
  US2 g_rec;
      ^
  $TESTCASE_ROOT/test.cpp:67:29: warning: taking address of packed member 'i' of class or structure 'P' may result in an unaligned pointer value
  int *addr_i(P *p) { return &p->i; }
                              ^~~~
  3 warnings generated.
  rocq c -w -notation-overridden -w -notation-incompatible-prefix test_17_cpp.v

  $ grep -o -E 'Dtypedef \(Nglobal \(Nid "(X|u16a)"\)\) \(Trealigned [0-9]+ [A-Za-z_]+\)' test_17_cpp.v
  Dtypedef (Nglobal (Nid "X")) (Trealigned 16 Tint)
  Dtypedef (Nglobal (Nid "u16a")) (Trealigned 1 Tushort)

The function bodies in order (a_over, a_under, a_ref, a_plain, s_over, a_var,
a_inc, a_e8, a_e1), then the two static assertions.

  $ grep -o -E '(Eint [0-9]+%Z|E(alignof|sizeof)[a-z_]* \(([^()]|\([^()]*\))*\)) Tulong' test_17_cpp.v
  Eint 16%Z Tulong
  Eint 1%Z Tulong
  Eint 16%Z Tulong
  Ealignof (inl Tint) Tulong
  Esizeof (inl (Trealigned 16 Tint)) Tulong
  Eint 16%Z Tulong
  Eint 4%Z Tulong
  Eint 8%Z Tulong
  Eint 1%Z Tulong
  Esizeof (inl (Trealigned 16 Tint)) Tulong
  Eint 16%Z Tulong
  Esizeof (inl (Trealigned 1 Tushort)) Tulong
  Eint 1%Z Tulong

A field placed below the alignment of its type, by a packed attribute, a
pragma or an under-aligned typedef, has a Trealigned type around its scalar
element type, with the alignment the layout guarantees. The comparison uses
the alignment BRiCk assumes, which for an enumeration is that of its
underlying type: E1 at offset 1 is wrapped, E8 at offset 4 is not.
Under-aligned fields of class type are still unsupported. (The counts
include member expressions, which carry the field's type.) Variables,
parameters and expressions of a scalar aligned typedef type have its
Trealigned type, under- or over-aligned (X is 16-aligned, X32 32-aligned and
L4 4-aligned), except values, which have no alignment; a variable of an
under-aligned typedef of a class type has an unsupported type. E stands for
the enumeration type, which older Clangs print through a shared type name.

  $ sed '/(Dtypedef /d' test_17_cpp.v | grep -o -E '\(Q[a-z_]+ \(Trealigned [0-9]+ (\([^()]*\)|[^() ]+)\)\)|\(Tarray \(Trealigned [0-9]+ (\([^()]*\)|[^() ]+)\) [0-9]+\)|\(Trealigned [0-9]+ (\([^()]*\)|[^() ]+)\)' | sed -E 's/\(Tenum n[0-9]+\)/E/; s/ t[0-9]+\)/ E)/' | sort | uniq -c
        3 (Qconst (Trealigned 1 Tshort))
        1 (Qconst (Trealigned 1 Tulonglong))
        7 (Tarray (Trealigned 1 Tulonglong) 2)
        6 (Tarray (Trealigned 1 Tushort) 1)
        9 (Trealigned 1 E)
       12 (Trealigned 1 Tint)
        1 (Trealigned 1 Tulonglong)
       20 (Trealigned 1 Tushort)
        5 (Trealigned 16 Tint)
        9 (Trealigned 2 Tint)
        3 (Trealigned 32 Tint)
        1 (Trealigned 4 Tlonglong)
  $ grep -o -E '"[^"]*not supported"|"under-aligned variable"' test_17_cpp.v
  "under-aligned fields of class type are not supported"
  "under-aligned variable"

Clang rejects an array whose element size is not a multiple of the element
alignment, so such a type cannot be an array element.

  $ cpp2v -o array.v array.cpp -- -std=c++17 2>&1 | grep -o 'error: .*'
  error: size of array element of type 'X' (aka 'int') (4 bytes) isn't a multiple of its alignment (16 bytes)
  [1]

A read of a packed field reads its Trealigned object and retypes the value
with a no-op cast, whose rule asks the prover to show the value has the new
type; an assignment stores at the Trealigned type, and so does a compound
assignment (below). Taking the address of a packed field and binding a
reference to it go through checked casts (below).

  $ tr -s ' \n' ' ' < test_17_cpp.v | sed -E 's/ t[0-9]+\)/ t_)/g' | grep -o -E 'Eunsupported "[^"]*under-aligned field"|\(Eassign \(Emember true \(Ecast Cl2r \(Evar "p" t_\)\) \(Field \(field_name.Id "i"\) false \(Trealigned 1 Tint\)\)\) \(Eint 5%Z Tint\) \(Trealigned 1 Tint\)\)|\(Ecast \(Cnoop Tint\) \(Ecast Cl2r \(Emember true \(Ecast Cl2r \(Evar "p" t_\)\) \(Field \(field_name.Id "i"\) false \(Trealigned 1 Tint\)\)\)\)\)' | sort | uniq -c
        1 (Eassign (Emember true (Ecast Cl2r (Evar "p" t_)) (Field (field_name.Id "i") false (Trealigned 1 Tint))) (Eint 5%Z Tint) (Trealigned 1 Tint))
        1 (Ecast (Cnoop Tint) (Ecast Cl2r (Emember true (Ecast Cl2r (Evar "p" t_)) (Field (field_name.Id "i") false (Trealigned 1 Tint)))))

The same accesses from templates of a record that is not a template, where
an assignment takes an optional type: a type-dependent one (in set and
set_free) has none, so the mparser keeps it unresolved, and the other (in
set_float) stores at the Trealigned type, as outside templates; so does a
read (in get). The instantiations come first, then the templates.

  $ check_cpp2v templ.cpp
  cpp2v -v -check-types -o templ_17_cpp.v templ.cpp -- -std=c++17 2>&1 | sed 's/^ *[0-9]* | //'
  rocq c -w -notation-overridden -w -notation-incompatible-prefix templ_17_cpp.v
  $ tr -s ' \n' ' ' < templ_17_cpp.v | sed -E 's/ t[0-9]+\)/ t_)/g' | grep -o -E '"v"\) false \(Trealigned 1 Tfloat\)\)\) (\(Ecast Cl2r \(Evar "[rf]" [^()]+\)\)|\(Evar "r" \(Tref \(Qconst \(Tparam "T"\)\)\)\)) (None|\(Some \(Trealigned 1 Tfloat\)\)|\(Trealigned 1 Tfloat\))|Ecast \(Cnoop Tfloat\) \(Ecast Cl2r \(Emember true \(Ethis'
  "v") false (Trealigned 1 Tfloat))) (Ecast Cl2r (Evar "r" t_)) (Trealigned 1 Tfloat)
  "v") false (Trealigned 1 Tfloat))) (Ecast Cl2r (Evar "f" Tfloat)) (Trealigned 1 Tfloat)
  Ecast (Cnoop Tfloat) (Ecast Cl2r (Emember true (Ethis
  "v") false (Trealigned 1 Tfloat))) (Ecast Cl2r (Evar "r" t_)) (Trealigned 1 Tfloat)
  "v") false (Trealigned 1 Tfloat))) (Evar "r" (Tref (Qconst (Tparam "T")))) None
  "v") false (Trealigned 1 Tfloat))) (Ecast Cl2r (Evar "f" Tfloat)) (Some (Trealigned 1 Tfloat))
  Ecast (Cnoop Tfloat) (Ecast Cl2r (Emember true (Ethis
  "v") false (Trealigned 1 Tfloat))) (Evar "r" (Tref (Qconst (Tparam "T")))) None

So do updates (in bump) and elements of packed arrays (in word), whose
operators also take an optional type in templates.

  $ tr -s ' \n' ' ' < templ_17_cpp.v | sed -E 's/ t[0-9]+\)/ t_)/g' | grep -o -E '"n"\) false \(Trealigned 1 Tuint\)\)\) (\(Ecast \(Cintegral Tuint\) \((Eint 1%Z Tint|Ecast Cl2r \(Evar "k" Tint\))\)\) |\(Evar "k" \(Tparam "T"\)\) )?(None|\(Some (\(Trealigned 1 Tuint\)|Tuint)\)|\(Trealigned 1 Tuint\)|Tuint)|"w"\) false \(Tarray \(Trealigned 1 Tushort\) 2\)\)\) \(Eint 1%Z Tint\) (\(Some )?\(Qconst \(Trealigned 1 Tushort\)\)'
  "n") false (Trealigned 1 Tuint))) (Ecast (Cintegral Tuint) (Eint 1%Z Tint)) (Trealigned 1 Tuint)
  "n") false (Trealigned 1 Tuint))) (Ecast (Cintegral Tuint) (Ecast Cl2r (Evar "k" Tint))) (Trealigned 1 Tuint)
  "n") false (Trealigned 1 Tuint))) (Trealigned 1 Tuint)
  "n") false (Trealigned 1 Tuint))) Tuint
  "w") false (Tarray (Trealigned 1 Tushort) 2))) (Eint 1%Z Tint) (Qconst (Trealigned 1 Tushort))
  "n") false (Trealigned 1 Tuint))) (Ecast (Cintegral Tuint) (Eint 1%Z Tint)) (Some (Trealigned 1 Tuint))
  "n") false (Trealigned 1 Tuint))) (Evar "k" (Tparam "T")) None
  "n") false (Trealigned 1 Tuint))) (Some (Trealigned 1 Tuint))
  "n") false (Trealigned 1 Tuint))) (Some Tuint)
  "w") false (Tarray (Trealigned 1 Tushort) 2))) (Eint 1%Z Tint) (Some (Qconst (Trealigned 1 Tushort))

An aligned allocation or deallocation function receives Clang's alignment of
the allocated type, which BRiCk computes from the type cpp2v prints: a new or
delete of a scalar typedef with an alignment attribute is supported, since its
Trealigned type has that alignment.

  $ tr -s ' \n' ' ' < test_17_cpp.v | grep -o -E 'Eunsupported "CXX(New|Delete)Expr"|Enew \(' | sort | uniq -c
        2 Enew (

BRiCk fixes integer sizes (except that of long) and the sizes of wchar_t,
char16_t and char32_t. It equates the alignment of integers and pointers with
their size. So cpp2v rejects targets that disagree: i386, where long long is
4-byte aligned, and 64-bit Windows, where wchar_t has 16 bits.

  $ cpp2v -o target.v target.cpp -- -std=c++17 --target=i386-linux-gnu 2>&1 | grep -o 'cpp2v does not support.*'
  cpp2v does not support this target: BRiCk assumes that long long has size and alignment 64 bits
  [1]
  $ cpp2v -o target.v target.cpp -- -std=c++17 --target=x86_64-windows-msvc 2>&1 | grep -o 'cpp2v does not support.*'
  cpp2v does not support this target: BRiCk assumes that wchar_t has size 32 bits
  [1]

With -malign-double, i386 has the alignments of BRiCk. But its x87 registers
change a signalling NaN to a quiet one, also for a copy.

  $ cpp2v -o target.v target.cpp -- -std=c++17 --target=i386-linux-gnu -malign-double 2>&1 | grep -o 'cpp2v does not support.*'
  cpp2v does not support this target: BRiCk assumes that a copy keeps the bits of a signalling NaN
  [1]

Clang loads and stores through a pointer or reference to an over-aligned type
with that type's alignment, and its optimizer relies on it (with
X32 *p = q, it folds the test of whether p is 32-aligned to true). For a
scalar typedef, the pointer's type is a pointer to Trealigned 32 Tint, and the
conversion from q, which Clang does not print, is a checked no-op cast: BRiCk
requires q to be 32-aligned, so the accesses in deref_over, index_over and
store_over and the builtin call in copy_over are supported. Otherwise, Clang
takes that alignment from a typedef attribute even for classes, arrays and
incomplete types, through implicit derived-to-base conversions, and from the
declaration a variable is accessed through, which BRiCk would trust without
a definition here that Clang allocates. So these are unsupported, in source
order: the access in arrow_over, the access in arr_over, the builtin call in
void_over, the accesses in redecl_over, extern_over and gnu_over, the member
access in base_over, the call in vcall_over, the use of the captured parameter
in capture_over, the initializations of the captured reference in the copy and
move constructors of its closure, the access in weak_over, the conversion in vbase_over and the
delete in delete_over. The accesses after them are supported: Clang allocates
variables (defined at their declared alignment) and temporaries, and lays out
records, and BRiCk takes record alignment from Clang. C++ requires every
definition of a variable declared with alignas to repeat it, so an extern
alignas declaration is trusted.

  $ check_cpp2v over.cpp
  cpp2v -v -check-types -o over_17_cpp.v over.cpp -- -std=c++17 2>&1 | sed 's/^ *[0-9]* | //'
  rocq c -w -notation-overridden -w -notation-incompatible-prefix over_17_cpp.v
  $ tr -s ' \n' ' ' < over_17_cpp.v | grep -o -E 'Eunsupported "[^"]*"'
  Eunsupported "MemberExpr"
  Eunsupported "ParenExpr"
  Eunsupported "CallExpr"
  Eunsupported "DeclRefExpr"
  Eunsupported "DeclRefExpr"
  Eunsupported "DeclRefExpr"
  Eunsupported "MemberExpr"
  Eunsupported "CXXMemberCallExpr"
  Eunsupported "MemberExpr"
  Eunsupported "MemberExpr"
  Eunsupported "MemberExpr"
  Eunsupported "DeclRefExpr"
  Eunsupported "ImplicitCastExpr"
  Eunsupported "CXXDeleteExpr"

C++ identifies types that differ only in the alignment of a typedef, such as
X32* and int*, so a function's name erases the alignment of its parameter
types.

  $ grep -o '"index_over")) function_qualifiers.N Ar_Definite ((Tptr Tint) :: nil)' over_17_cpp.v
  "index_over")) function_qualifiers.N Ar_Definite ((Tptr Tint) :: nil)

The compilers do not always use the alignment of the typedef for a temporary, so
cpp2v prints the natural one, and a no-op cast of the temporary to the reference
type asks for a proof of the alignment. So each reference to a Trealigned type in
the arguments below is the target of a check.

  $ check_cpp2v over_temps.cpp
  cpp2v -v -check-types -o over_temps_17_cpp.v over_temps.cpp -- -std=c++17 2>&1 | sed 's/^ *[0-9]* | //'
  $TESTCASE_ROOT/over_temps.cpp:22:27: warning: passing 4-byte aligned argument to 64-byte aligned parameter 1 of 'lowI64' may result in an unaligned pointer access
  void i_literal() { lowI64(5); }
                            ^
  $TESTCASE_ROOT/over_temps.cpp:24:29: warning: passing 32-byte aligned argument to 64-byte aligned parameter 1 of 'lowO' may result in an unaligned pointer access
  void o_mixed(bool b) { lowO(b ? O{1} : S{2}); }
                              ^
  $TESTCASE_ROOT/over_temps.cpp:26:28: warning: passing 4-byte aligned argument to 64-byte aligned parameter 1 of 'lowI64' may result in an unaligned pointer access
  void i_ref_cast() { lowI64(static_cast<const int &>(make_int())); }
                             ^
  $TESTCASE_ROOT/over_temps.cpp:34:53: warning: passing 4-byte aligned argument to 64-byte aligned parameter 1 of 'lowI64' may result in an unaligned pointer access
  template <const I64 &R> void i_parameter() { lowI64(R); }
                                                      ^
  $TESTCASE_ROOT/over_temps.cpp:36:15: note: in instantiation of function template specialization 'i_parameter<plain>' requested here
  template void i_parameter<plain>();
                ^
  4 warnings generated.
  rocq c -w -notation-overridden -w -notation-incompatible-prefix over_temps_17_cpp.v
  $ tr -s ' \n' ' ' < over_temps_17_cpp.v | awk -f arguments.awk
  i_brace: cast to reference to Trealigned 64 Tint, Ematerialize_temp, cast to Tint
  i_call: cast to reference to Trealigned 64 Tint, Ematerialize_temp, cast to Tint
  o_brace: cast to reference to Trealigned 64 t4, Ematerialize_temp, cast to t4
  o_call: cast to reference to Trealigned 64 t4, Ematerialize_temp, cast to t4
  i_cast: cast to reference to Trealigned 64 Tint, Ematerialize_temp, cast to Tint
  i_literal: cast to reference to Trealigned 64 Tint, Ematerialize_temp, cast to Tint
  o_cast: cast to reference to Trealigned 64 t4, Ematerialize_temp, cast to t4
  o_mixed: cast to reference to Trealigned 64 t4, Ematerialize_temp, cast to t4
  o_copy: cast to reference to Trealigned 64 t4, Ematerialize_temp, cast to t4, cast to reference to t4
  i_ref_cast: cast to reference to Trealigned 64 Tint, Ematerialize_temp, cast to Tint
  i_natural_call: cast to reference to Tint, Ematerialize_temp, cast to Tint
  i_natural_ref: cast to reference to Tint, Ematerialize_temp, cast to Tint
  o_natural_ref: cast to reference to t4, Ematerialize_temp, cast to t4
  i_parameter: cast to reference to Trealigned 64 Tint, cast to reference to Tint

An alignment attribute on a typedef can also lower the alignment, below the
alignment BRiCk assumes for the erased type. Clang allocates temporaries of
such a type at the typedef's alignment, also under an explicit cast to the
natural type, so they are unsupported (also for scalars, where Clang can use
the natural alignment), and so are class and array prvalues of such a type,
which Clang initializes in a slot at the typedef's alignment when their context
provides none (e.g. when they are discarded, with no MaterializeTemporaryExpr).
Without an alignment argument, new only guarantees the default new alignment,
so a plain new or delete of such a type whose erased type needs more is
unsupported.

  $ check_cpp2v under.cpp
  cpp2v -v -check-types -o under_17_cpp.v under.cpp -- -std=c++17 2>&1 | sed 's/^ *[0-9]* | //'
  $TESTCASE_ROOT/under.cpp:18:39: warning: passing 1-byte aligned argument to 32-byte aligned parameter 'this' of 'S' may result in an unaligned pointer access
  unsigned long temp_rec() { return low(U{7}); }
                                        ^
  $TESTCASE_ROOT/under.cpp:18:39: warning: passing 1-byte aligned argument to 32-byte aligned parameter 1 of 'low' may result in an unaligned pointer access
  $TESTCASE_ROOT/under.cpp:20:30: warning: passing 1-byte aligned argument to 4-byte aligned parameter 1 of 'take' may result in an unaligned pointer access
  int temp_int() { return take(I1(5)); }
                               ^
  $TESTCASE_ROOT/under.cpp:23:27: warning: passing 1-byte aligned argument to 32-byte aligned parameter 'this' of 'S' may result in an unaligned pointer access
  U *new_rec() { return new U; }
                            ^
  $TESTCASE_ROOT/under.cpp:29:23: warning: passing 1-byte aligned argument to 32-byte aligned parameter 'this' of 'S' may result in an unaligned pointer access
  void discard_ctor() { U(); }
                        ^
  $TESTCASE_ROOT/under.cpp:30:31: warning: passing 1-byte aligned argument to 32-byte aligned parameter 'this' of 'S' may result in an unaligned pointer access
  void discard_comma() { (void)(U(), 0); }
                                ^
  6 warnings generated.
  rocq c -w -notation-overridden -w -notation-incompatible-prefix under_17_cpp.v
  $ tr -s ' \n' ' ' < under_17_cpp.v | grep -o -E 'Eunsupported "[^"]*"'
  Eunsupported "MaterializeTemporaryExpr"
  Eunsupported "MaterializeTemporaryExpr"
  Eunsupported "MaterializeTemporaryExpr"
  Eunsupported "MaterializeTemporaryExpr"
  Eunsupported "CXXNewExpr"
  Eunsupported "CXXDeleteExpr"
  Eunsupported "CallExpr"
  Eunsupported "CXXTemporaryObjectExpr"
  Eunsupported "CXXTemporaryObjectExpr"
  Eunsupported "ConditionalOperator"

Clang generates the code of a function from its canonical type, which has no
typedefs. So it assumes the natural alignment behind a parameter or a result
of a reference type, also if a typedef lowers it, and GCC does not. A function
with such a parameter or result in one of its declarations (r_) is
unsupported. So are the calls to one (c_), directly or through a pointer, and
the uses of its name (n_). Pointers to these typedefs, other references, and
references to the natural type are supported (k_).

  $ check_cpp2v references.cpp
  cpp2v -v -check-types -o references_17_cpp.v references.cpp -- -std=c++17 2>&1 | sed 's/^ *[0-9]* | //'
  $TESTCASE_ROOT/references.cpp:103:38: warning: passing 1-byte aligned argument to 4-byte aligned parameter 1 of 's_template<int>' may result in an unaligned pointer access
  void k_template(P &p) { s_template(p.i); }
                                       ^
  $TESTCASE_ROOT/references.cpp:104:83: warning: passing 1-byte aligned argument to 4-byte aligned parameter 1 may result in an unaligned pointer access
  void k_pointer_natural(void (*f)(I1 &), void (*g)(int &), P &p) { (p.x ? f : g)(p.i); }
                                                                                    ^
  2 warnings generated.
  rocq c -w -notation-overridden -w -notation-incompatible-prefix references_17_cpp.v
  $ cpp2v --no-sharing -o references.v references.cpp -- -std=c++17 2>&1 | grep -o 'error: .*'
  [1]
  $ tr -s ' \n' ' ' < references.v | sed -E 's/ \((D(function|method|unsupported|link)) /\n\1 /g' > declarations.txt
  $ sed -n -E 's/function_qualifiers\.//g; s/^Dunsupported (.*) "references to under-aligned types are not supported as parameters or results"\)$/\1/p' declarations.txt
  (Nfunction (Nglobal (Nid "r_rvalue")) N Ar_Definite ((Trv_ref Tint) :: nil))
  (Nfunction (Nglobal (Nid "r_incomplete")) N Ar_Definite ((Tref (Tnamed (Nglobal (Nid "Incomplete")))) :: nil))
  (Nfunction (Nglobal (Nid "r_elements")) N Ar_Definite ((Tref (Qconst (Tarray Tint 2))) :: nil))
  (Nfunction (Nglobal (Nid "r_unbounded")) N Ar_Definite ((Tref (Qconst (Tincomplete_array Tint))) :: nil))
  (Nfunction (Nglobal (Nid "r_array")) N Ar_Definite ((Tref (Qconst (Tarray Tint 2))) :: nil))
  (Nfunction (Nglobal (Nid "r_second")) N Ar_Definite (Tint :: (Tref (Qconst Tint)) :: nil))
  (Nfunction (Nglobal (Nid "r_transformed")) N Ar_Definite ((Tref (Qconst Tint)) :: nil))
  (Nfunction (Nglobal (Nid "r_enumeration")) N Ar_Definite ((Tref (Tenum (Nglobal (Nid "Enumeration")))) :: nil))
  (Nfunction (Nglobal (Nid "r_referent")) N Ar_Definite ((Tref (Qconst Tint)) :: nil))
  (Nconversion (Nscoped (Nglobal (Nid "R")) Nop_conv) N (Tref Tint))
  (Nfunction (Nscoped (Nglobal (Nid "R")) (Nop OOPlusEqual)) N Ar_Definite ((Tref (Qconst Tint)) :: nil))
  (Nfunction (Nscoped (Nglobal (Nid "R")) (Nop OOCall)) Nc Ar_Definite ((Tref (Qconst Tint)) :: nil))
  (Nfunction (Nscoped (Nglobal (Nid "R")) (Nid "method")) N Ar_Definite ((Tref (Qconst Tint)) :: nil))
  (Nfunction (Nscoped (Nglobal (Nid "R")) (Nid "fun")) N Ar_Definite ((Tref (Qconst Tint)) :: nil))
  (Nfunction (Nglobal (Nop OOMinus)) N Ar_Definite ((Tref (Tnamed (Nglobal (Nid "R")))) :: (Tref (Qconst Tint)) :: nil))
  (Nfunction (Nglobal (Nop (OONew false))) N Ar_Definite (Tulong :: (Tref (Qconst Tint)) :: nil))
  (Nfunction (Nglobal (Nop (OODelete false))) N Ar_Definite ((Tptr Tvoid) :: (Tptr (Qconst Tchar)) :: (Tref (Qconst Tint)) :: nil))
  (Nfunction (Nscoped (Nscoped (Nfunction (Nglobal (Nid "c_lambda")) N Ar_Definite ((Tref (Tnamed (Nglobal (Nid "P")))) :: nil)) (Nanon 0)) (Nid "__invoke")) N Ar_Definite ((Tref Tint) :: nil))
  (Nfunction (Nglobal (Nid "r_scalar")) N Ar_Definite ((Tref (Qconst Tint)) :: nil))
  (Nfunction (Nglobal (Nid "r_class")) N Ar_Definite ((Tref (Qconst (Tnamed (Nglobal (Nid "S"))))) :: nil))
  (Nfunction (Nglobal (Nid "r_reference")) N Ar_Definite ((Tref (Qconst Tint)) :: nil))
  (Nfunction (Nglobal (Nid "r_redeclared")) N Ar_Definite ((Tref (Qconst Tint)) :: nil))
  (Nfunction (Nglobal (Nid "r_result")) N Ar_Definite ((Tref (Tnamed (Nglobal (Nid "P")))) :: nil))
  (Ninst (Ntemplate_fn (Nglobal (Nid "r_template")) N Ar_Definite ((Tparam "0") :: (Tref (Qconst Tint)) :: nil) (Some Tvoid) (Ktype :: nil)) ((Atype Tint) :: nil))
  (Nfunction (Nscoped (Nglobal (Nid "R")) Nctor) N Ar_Definite ((Tref Tint) :: nil))
  (Nfunction (Nscoped (Nglobal (Nid "Inheriting")) Nctor) N Ar_Definite ((Tref Tint) :: nil))
  (Nfunction (Nscoped (Ninst (Nglobal (Nid "Template")) ((Atype Tint) :: nil)) (Nid "r_definition")) N Ar_Definite ((Tref (Qconst Tint)) :: nil))
  (Nfunction (Nscoped (Nscoped (Nfunction (Nglobal (Nid "c_lambda")) N Ar_Definite ((Tref (Tnamed (Nglobal (Nid "P")))) :: nil)) (Nanon 0)) (Nop OOCall)) Nc Ar_Definite ((Tref Tint) :: nil))
  $ grep -E '^Dfunction [^"]*"[cnk]_' declarations.txt | sed -E 's/^[^"]*"([a-z_]+)".*(Eunsupported "[^"]*").*/\1: \2/; s/^Dfunction [^"]*"([a-z_]+)".*/\1: supported/'
  c_scalar: Eunsupported "CallExpr"
  c_natural: Eunsupported "CallExpr"
  c_temporary: Eunsupported "CallExpr"
  c_result: Eunsupported "CallExpr"
  c_redeclared: Eunsupported "CallExpr"
  c_template: Eunsupported "CallExpr"
  c_in_template: Eunsupported "CallExpr"
  c_constructor: Eunsupported "CXXConstructExpr"
  c_inherited: Eunsupported "CXXConstructExpr"
  c_conversion: Eunsupported "CXXMemberCallExpr"
  c_member_operator: Eunsupported "CXXOperatorCallExpr"
  c_call_operator: Eunsupported "CXXOperatorCallExpr"
  c_operator: Eunsupported "CXXOperatorCallExpr"
  c_method: Eunsupported "CXXMemberCallExpr"
  c_static: Eunsupported "CallExpr"
  c_lambda: Eunsupported "CXXOperatorCallExpr"
  c_pointer: Eunsupported "CallExpr"
  c_reference: Eunsupported "CallExpr"
  c_pointer_typedef: Eunsupported "CallExpr"
  c_pointer_result: Eunsupported "CallExpr"
  c_member_pointer: Eunsupported "CXXMemberCallExpr"
  c_placement_new: Eunsupported "CXXNewExpr"
  c_placement_delete: Eunsupported "CXXNewExpr"
  c_definition: Eunsupported "CallExpr"
  n_function: Eunsupported "DeclRefExpr"
  n_address: Eunsupported "UnaryOperator"
  n_static: Eunsupported "MemberExpr"
  n_member: Eunsupported "UnaryOperator"
  k_pointer: supported
  k_value: supported
  k_pointer_ref: supported
  k_natural: supported
  k_over: supported
  k_bound: supported
  k_template: supported
  k_pointer_natural: supported
  k_callback: supported
  k_load: supported
  k_local: supported

Every way to pack a record goes through Clang's layout, so they all give the
same wrappers: the attribute on one field, the C++11 attribute spelling, a
pragma without push (reset by an empty pragma), a member's alignas capped by
a pragma, a packed array field, and the command-line flag. A packed field of
class type is unsupported, while its own type is laid out normally. The
fields in order, with their types and offsets in bits:

  $ cpp2v -o ways.v ways.cpp -- -std=c++17 2>&1 | grep -o 'error: .*'
  [1]
  $ grep -o -E 'mkMember \(field_name.Id "[a-z]+"\) (\([^()]*(\([^()]*\))?[^()]*\)|T[a-z]+) false None|Build_LayoutInfo [0-9]+|Dunsupported n[0-9]+ "[^"]*"' ways.v | sed -E 's/Dunsupported n[0-9]+/Dunsupported/'
  mkMember (field_name.Id "c") Tchar false None
  Build_LayoutInfo 0
  mkMember (field_name.Id "i") (Trealigned 1 Tint) false None
  Build_LayoutInfo 8
  mkMember (field_name.Id "c") Tchar false None
  Build_LayoutInfo 0
  mkMember (field_name.Id "i") (Trealigned 1 Tint) false None
  Build_LayoutInfo 8
  mkMember (field_name.Id "c") Tchar false None
  Build_LayoutInfo 0
  mkMember (field_name.Id "i") (Trealigned 1 Tint) false None
  Build_LayoutInfo 8
  mkMember (field_name.Id "c") Tchar false None
  Build_LayoutInfo 0
  mkMember (field_name.Id "i") Tint false None
  Build_LayoutInfo 32
  mkMember (field_name.Id "c") Tchar false None
  Build_LayoutInfo 0
  mkMember (field_name.Id "l") (Trealigned 2 Tlong) false None
  Build_LayoutInfo 16
  mkMember (field_name.Id "i") (Trealigned 2 Tint) false None
  Build_LayoutInfo 80
  mkMember (field_name.Id "c") Tchar false None
  Build_LayoutInfo 0
  mkMember (field_name.Id "a") (Tarray (Trealigned 1 Tshort) 3) false None
  Build_LayoutInfo 8
  Dunsupported "under-aligned fields of class type are not supported"
  mkMember (field_name.Id "d") Tchar false None
  Build_LayoutInfo 0
  mkMember (field_name.Id "j") Tint false None
  Build_LayoutInfo 32

  $ cpp2v -o flag.v flag.cpp -- -std=c++17 -fpack-struct=1 2>&1 | grep -o 'error: .*'
  [1]
  $ grep -o -E 'mkMember \(field_name.Id "[a-z]+"\) (\([^()]*(\([^()]*\))?[^()]*\)|T[a-z]+) false None|Build_LayoutInfo [0-9]+' flag.v
  mkMember (field_name.Id "c") Tchar false None
  Build_LayoutInfo 0
  mkMember (field_name.Id "i") (Trealigned 1 Tint) false None
  Build_LayoutInfo 8

Updates of packed fields: an assignment can be read, compound assignments and
increments are printed at the field's Trealigned type (BRiCk computes them at
the underlying type), and the operands of void casts, for increments and
commas count as discarded. Elements of a packed array field are accessed at
their Trealigned type, and the initializers of such a field (aggregate, value
initialization, copy loops) have Trealigned element types.

Elsewhere Clang uses a packed object at its natural type (binding a reference,
a decay, the address of an update): cpp2v prints a no-op cast to that type,
whose rule asks the prover to show the natural alignment Clang assumes. The
address of a packed object points to its Trealigned type; a pointer cast
converting it (to void* or char* here, also in the implicit assignment
operators' memcpy) checks the target type's alignment instead, and otherwise a
no-op cast to the pointer type does.

  $ check_cpp2v updates.cpp
  cpp2v -v -check-types -o updates_17_cpp.v updates.cpp -- -std=c++17 2>&1 | sed 's/^ *[0-9]* | //'
  $TESTCASE_ROOT/updates.cpp:25:36: warning: taking address of packed member 'len' of class or structure 'H' may result in an unaligned pointer value
  unsigned int *addr(H *h) { return &h->len; }
                                     ^~~~~~
  1 warning generated.
  rocq c -w -notation-overridden -w -notation-incompatible-prefix updates_17_cpp.v
  $ grep -o -E 'E(assign|assign_op [A-Za-z]+|preinc|postinc|subscript|arrayloop_init|initlist|implicit_init)\b|Trealigned [0-9]+ [A-Za-z]+|Eunsupported "[^"]*"' updates_17_cpp.v | sort | uniq -c
        6 Earrayloop_init
        7 Eassign
        1 Eassign_op Badd
        4 Eimplicit_init
        6 Einitlist
        2 Epostinc
        4 Epreinc
       12 Esubscript
       28 Trealigned 1 Tshort
       26 Trealigned 1 Tuint
       24 Trealigned 1 Tushort
  $ tr -s ' \n' ' ' < updates_17_cpp.v | grep -o -E 'Ecast \(Cnoop \(T(ref|rv_ref) [^ ()]+\)\) \(E[a-z_]+|Ecast \(Cnoop [^ ()]+\) \(Eaddrof|Ecast \(Cbitcast [^ ()]+\) \(Eaddrof|Ecstyle_cast \(Cbitcast [^ ()]+\) [^ ()]+ \(Eaddrof' | sed -E 's/ t[0-9]+/ t_/g' | sort | uniq -c
        9 Ecast (Cbitcast t_) (Eaddrof
        1 Ecast (Cnoop (Tref Tuint)) (Emember
        1 Ecast (Cnoop (Tref t_)) (Emember
        1 Ecast (Cnoop (Tref t_)) (Esubscript
        2 Ecast (Cnoop t_) (Eaddrof
        1 Ecstyle_cast (Cbitcast t_) t_ (Eaddrof

A use of an aligned typedef of a class, union or array type prints the type
that the declaration of the typedef has: in a function type, a variable and a
field. The declarations of record_ptr and array_ptr, the variable and the
fields share the types of the parameters. A function name erases the
alignment.

  $ cpp2v -o uses.v uses.cpp -- -std=c++17 2>&1 | grep -o 'error: .*'
  [1]
  $ grep -o -E 'type := \(Tptr .*Trealigned.*' uses.v
  type := (Tptr (Qconst (Trealigned 1 (Tnamed (Nglobal (Nid "Record")))))).
  type := (Tptr (Trealigned 16 (Tnamed (Nglobal (Nid "Union"))))).
  type := (Tptr (Trealigned 16 (Tarray Tshort 3))).
  $ grep -o -E '"take_[a-z]+"\)\) function_qualifiers\.N Ar_Definite \(.* :: nil\)' uses.v
  "take_alias")) function_qualifiers.N Ar_Definite ((Tptr (Qconst (Tnamed (Nglobal (Nid "Record"))))) :: nil)
  "take_ptr")) function_qualifiers.N Ar_Definite ((Tptr (Qconst (Tnamed (Nglobal (Nid "Record"))))) :: nil)
  "take_union")) function_qualifiers.N Ar_Definite ((Tptr (Tnamed (Nglobal (Nid "Union")))) :: nil)
  "take_array")) function_qualifiers.N Ar_Definite ((Tptr (Tarray Tshort 3)) :: nil)
  $ grep -o -E 'Dtypedef \(Nglobal \(Nid "[a-z]+_ptr"\)\) t[0-9]+|Dvariable \(Nglobal \(Nid "g_ptr"\)\) t[0-9]+|mkMember \(field_name.Id "[ha]"\) t[0-9]+' uses.v
  Dtypedef (Nglobal (Nid "record_ptr")) t1
  Dtypedef (Nglobal (Nid "array_ptr")) t3
  Dvariable (Nglobal (Nid "g_ptr")) t1
  mkMember (field_name.Id "h") t2
  mkMember (field_name.Id "a") t3

The alignment of a typedef does not exceed the alignment Clang gives the
object. A field that the record layout aligns below its typedef prints at the
alignment of the layout, and alignof of the field is Clang's constant. A
record with such a field of class type is unsupported, and so is a function
with a by-value parameter of an over-aligned class typedef, which the ABI can
pass at a lower alignment.

  $ check_cpp2v limits.cpp
  cpp2v -v -check-types -o limits_17_cpp.v limits.cpp -- -std=c++17 2>&1 | sed 's/^ *[0-9]* | //'
  $TESTCASE_ROOT/limits.cpp:15:44: warning: 'alignof' applied to an expression is a GNU extension
  unsigned long a_scalar(Packed *p) { return alignof(p->n); } // GNU extension
                                             ^
  $TESTCASE_ROOT/limits.cpp:16:43: warning: 'alignof' applied to an expression is a GNU extension
  unsigned long a_array(Packed *p) { return alignof(p->a); } // GNU extension
                                            ^
  2 warnings generated.
  rocq c -w -notation-overridden -w -notation-incompatible-prefix limits_17_cpp.v
  $ grep -o -E 'mkMember \(field_name.Id "[na]"\) \([^()]*(\([^()]*\))?[^()]*\)' limits_17_cpp.v
  mkMember (field_name.Id "n") (Trealigned 4 Tint)
  mkMember (field_name.Id "a") (Tarray (Trealigned 4 Tint) 2)
  $ grep -o -E 'Dunsupported n[0-9]+ "[^"]*"' limits_17_cpp.v | sed -E 's/ n[0-9]+/ n_/'
  Dunsupported n_ "under-aligned fields of class type are not supported"
  Dunsupported n_ "parameters of over-aligned types are not supported"
  $ grep -c -E 'Sreturn_val \(Eint 4%Z Tulong\)' limits_17_cpp.v
  2

A function type records the alignments in its parameter types. A conversion
between function pointer types that differ only in these alignments is a
no-op cast.

  $ tr -s ' \n' ' ' < limits_17_cpp.v | grep -o -E 'Ecast \(Cnoop t[0-9]+\) \(E[a-z_]+ \(?[A-Za-z0-9_]+' | sed -E 's/ t[0-9]+/ t_/g'
  Ecast (Cnoop t_) (Ecast Cfun2ptr
  Ecast (Cnoop t_) (Ecast Cl2r
