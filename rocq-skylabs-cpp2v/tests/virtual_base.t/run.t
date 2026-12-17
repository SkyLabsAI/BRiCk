cpp2v emits a class with a virtual base (direct or indirect) as a Dvstruct,
which records its non-virtual bases and its virtual bases separately.

Clang's path for a conversion to a base starts at its last virtual step and
skips the classes before it. That virtual step, from the source class to one of
its virtual bases, is a Cderived2vbase; the non-virtual steps after it are a
Cderived2base of it. A conversion whose steps all go to non-virtual bases is a
Cderived2base or Cbase2derived, also out of a class with virtual bases. The
file type-checks.

  $ check_cpp2v test.cpp
  cpp2v -v -check-types -o test_17_cpp.v test.cpp -- -std=c++17 2>&1 | sed 's/^ *[0-9]* | //'
  rocq c -w -notation-overridden -w -notation-incompatible-prefix test_17_cpp.v

No conversion here is unsupported: the copy constructors convert to the
virtual base VB, and those of F and G also to their non-virtual bases M, L and
R; X converts to and from NB; LA converts to A0, a base of its virtual base
VA. Also without elaboration, cpp2v defines the defaulted members that clang
declares, so the counts include the conversions in these members.

  $ cpp2v --no-elaborate -vv -o sites.v test.cpp -- -std=c++17 2>&1 | grep 'unsupported cast'
  [1]
  $ grep -o 'C\(derived2base\|base2derived\|derived2vbase\|unsupported\)' sites.v | sort | uniq -c
        2 Cbase2derived
       32 Cderived2base
       41 Cderived2vbase

The conversions of LA to A0 (by reference and by pointer) are a Cderived2base
of a Cderived2vbase.

  $ grep -A1 '(Cderived2base nil' sites.v | grep -c 'Ecast (Cderived2vbase'
  2

Every class above with a virtual base is a Dvstruct, including F and G, whose
virtual base is indirect.

  $ grep -c '(Dvstruct' test_17_cpp.v
  9

An explicit destructor call destroys a complete object, virtual bases
included. cpp2v prints it as a member call; BRiCk's
[wp_operand_member_call_dtor_complete] destroys the complete object.

  $ cat > dtor.cpp <<EOF
  > struct VB { int v; };
  > struct D : virtual VB { };
  > void f(D &d) { d.~D(); }
  > EOF
  $ cpp2v --no-elaborate -o dtor.v dtor.cpp -- -std=c++17 2>&1 | sed 's|<.*/|<|'
  $ grep -c 'Eunsupported "CXXMemberCallExpr"' dtor.v
  0
  [1]
  $ grep -A2 'Emember_call' dtor.v | grep -c '(Evar "d"'
  1

The two last lists of a Build_VStruct hold the virtual bases that are not
public bases of the class, and the virtual bases that a public and a non-public
path both reach. A virtual base is public if one path to it has only public
steps ([class.paths]/1): V is not public in P, but it is public in Q, where
both kinds of path reach it.

  $ cat > access.cpp <<EOF
  > struct V { int v; };
  > struct W { int w; };
  > struct P : private virtual V, protected virtual W { };
  > struct Q : P, virtual V { };
  > EOF
  $ cpp2v --no-elaborate -o access.v access.cpp -- -std=c++17
  $ grep -A16 '(Dvstruct' access.v | grep -o '^ *(n[0-9].*nil)))$'
          (n1 :: n8 :: nil) (nil)))
          (n8 :: nil) (n1 :: nil)))
