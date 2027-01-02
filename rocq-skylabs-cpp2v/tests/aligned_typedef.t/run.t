Members with less than their natural alignment, and attributes on variables. For
typedefs with an alignment attribute, see aligned_typedef_uses.t.

  $ check_cpp2v test.cpp
  cpp2v -v -check-types -o test_17_cpp.v test.cpp -- -std=c++17 2>&1 | sed 's/^ *[0-9]* | //'
  $TESTCASE_ROOT/test.cpp:5:39: warning: 'alignof' applied to an expression is a GNU extension
  unsigned long a_member(V *v) { return alignof(v->s); } // GNU extension
                                        ^
  $TESTCASE_ROOT/test.cpp:33:29: warning: taking address of packed member 'i' of class or structure 'P' may result in an unaligned pointer value
  int *addr_i(P *p) { return &p->i; }
                              ^~~~
  2 warnings generated.
  rocq c -w -notation-overridden -w -notation-incompatible-prefix test_17_cpp.v

cpp2v prints Clang's constant for alignof of a member of a packed class:

  $ grep -o -E '(Eint [0-9]+%Z|E(alignof|sizeof)[a-z_]* \(([^()]|\([^()]*\))*\)) Tulong' test_17_cpp.v
  Ealignof (inl Tint) Tulong
  Eint 1%Z Tulong

A field placed below the alignment of its type, by a packed attribute, a
pragma or an under-aligned typedef, has a Trealigned type around its scalar
element type, with the alignment the layout guarantees. Under-aligned fields of
class type are still unsupported. (The counts include member expressions, which
carry the field's type.) A scalar variable with an attribute that lowers its
alignment has a Trealigned type too, and one of a class type has an unsupported
type. E stands for the enumeration type, which older Clangs print through a shared
type name.

  $ sed '/(Dtypedef /d' test_17_cpp.v | grep -o -E '\(Q[a-z_]+ \(Trealigned [0-9]+ (\([^()]*\)|[^() ]+)\)\)|\(Tarray \(Trealigned [0-9]+ (\([^()]*\)|[^() ]+)\) [0-9]+\)|\(Trealigned [0-9]+ (\([^()]*\)|[^() ]+)\)' | sed -E 's/\(Tenum n[0-9]+\)/E/; s/ t[0-9]+\)/ E)/' | sort | uniq -c
        3 (Qconst (Trealigned 1 Tshort))
        1 (Qconst (Trealigned 1 Tulonglong))
        7 (Tarray (Trealigned 1 Tulonglong) 2)
        9 (Trealigned 1 E)
       12 (Trealigned 1 Tint)
        9 (Trealigned 1 Tshort)
        1 (Trealigned 1 Tulonglong)
       10 (Trealigned 1 Tushort)
        9 (Trealigned 2 Tint)
  $ grep -o -E '"[^"]*not supported"|"under-aligned variable"' test_17_cpp.v
  "under-aligned fields of class type are not supported"
  "under-aligned variable"
  "under-aligned variable"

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

Clang takes the alignment of a variable from the declaration that it sees. BRiCk
does not trust an alignment attribute there if the definition can have less. So
these accesses are unsupported, in source order: extern_over, address_over,
member_over and weak_over. The accesses after them are supported. C++ requires
every definition of a variable declared with alignas to repeat it, so an extern
alignas declaration is trusted.

  $ check_cpp2v variables.cpp
  cpp2v -v -check-types -o variables_17_cpp.v variables.cpp -- -std=c++17 2>&1 | sed 's/^ *[0-9]* | //'
  rocq c -w -notation-overridden -w -notation-incompatible-prefix variables_17_cpp.v

  $ tr -s ' \n' ' ' < variables_17_cpp.v | grep -o -E 'Eunsupported "[^"]*"'
  Eunsupported "DeclRefExpr"
  Eunsupported "DeclRefExpr"
  Eunsupported "MemberExpr"
  Eunsupported "DeclRefExpr"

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
