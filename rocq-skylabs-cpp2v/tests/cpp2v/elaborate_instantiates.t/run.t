Elaboration speculatively defines members that the program never odr-uses
([dcl.fct.def.default]/5).  If that instantiates an ill-formed template,
cpp2v discards the generated body instead of rejecting the translation unit.

This is the original regression: merely including [<chrono>] must work, even
when nothing from the header is used.

  $ cpp2v_command -o chrono.v chrono.cpp -- -std=c++20 > /dev/null 2>&1
  $ cpp2v_command -o chrono.v chrono.cpp --elaborate -- -std=c++20 > /dev/null 2>&1

[X] is never copied, so [W<int>]'s copy constructor is not needed ([temp.inst]/4).

  $ check_cpp2v body.cpp
  cpp2v -v -check-types -o body_17_cpp.v body.cpp -- -std=c++17 2>&1 | sed 's/^ *[0-9]* | //'
  rocq c -w -notation-overridden -w -notation-incompatible-prefix body_17_cpp.v
  $ CRAM_CPP2VFLAGS=--elaborate check_cpp2v body.cpp
  cpp2v -v -check-types -o body_17_cpp.v body.cpp --elaborate -- -std=c++17 2>&1 | sed 's/^ *[0-9]* | //'
  rocq c -w -notation-overridden -w -notation-incompatible-prefix body_17_cpp.v
  $ rocq c body_check.v
  $ CRAM_CPP2VFLAGS=--no-elaborate check_cpp2v body.cpp
  cpp2v -v -check-types -o body_17_cpp.v body.cpp --no-elaborate -- -std=c++17 2>&1 | sed 's/^ *[0-9]* | //'
  rocq c -w -notation-overridden -w -notation-incompatible-prefix body_17_cpp.v

[X] is never default-constructed, so [M<int>]'s default argument is not
needed ([temp.inst]/14).

  $ check_cpp2v default_arg.cpp
  cpp2v -v -check-types -o default_arg_17_cpp.v default_arg.cpp -- -std=c++17 2>&1 | sed 's/^ *[0-9]* | //'
  rocq c -w -notation-overridden -w -notation-incompatible-prefix default_arg_17_cpp.v
  $ CRAM_CPP2VFLAGS=--elaborate check_cpp2v default_arg.cpp
  cpp2v -v -check-types -o default_arg_17_cpp.v default_arg.cpp --elaborate -- -std=c++17 2>&1 | sed 's/^ *[0-9]* | //'
  rocq c -w -notation-overridden -w -notation-incompatible-prefix default_arg_17_cpp.v
  $ CRAM_CPP2VFLAGS=--no-elaborate check_cpp2v default_arg.cpp
  cpp2v -v -check-types -o default_arg_17_cpp.v default_arg.cpp --no-elaborate -- -std=c++17 2>&1 | sed 's/^ *[0-9]* | //'
  rocq c -w -notation-overridden -w -notation-incompatible-prefix default_arg_17_cpp.v

The speculative definition must not change what the program itself needs.

[g] copies [X], so the program needs [W<int>]'s copy constructor, and the
program is ill-formed.  cpp2v must reject it, as clang does.

  $ check_cpp2v later_use.cpp
  cpp2v -v -check-types -o later_use_17_cpp.v later_use.cpp -- -std=c++17 2>&1 | sed 's/^ *[0-9]* | //'
  $TESTCASE_ROOT/later_use.cpp:3:32: error: static assertion failed due to requirement 'sizeof(int) == 0': W<T>::W(const W&) instantiated
    W(const W &) { static_assert(sizeof(T) == 0, "W<T>::W(const W&) instantiated"); }
                                 ^~~~~~~~~~~~~~
  $TESTCASE_ROOT/later_use.cpp:5:8: note: in instantiation of member function 'W<int>::W' requested here
  struct X { W<int> w; };
         ^
  $TESTCASE_ROOT/later_use.cpp:3:42: note: expression evaluates to '4 == 0'
    W(const W &) { static_assert(sizeof(T) == 0, "W<T>::W(const W&) instantiated"); }
                                 ~~~~~~~~~~^~~~
  1 error generated.
  Error while processing $TESTCASE_ROOT/later_use.cpp.
  rocq c -w -notation-overridden -w -notation-incompatible-prefix later_use_17_cpp.v
  Error: Can't find file ./later_use_17_cpp.v
  [1]

[g] copies [X], so clang instantiates [W<int>]'s copy constructor and warns.
cpp2v must show the same warning.

  $ CRAM_CXXFLAGS=-Wsign-compare check_cpp2v warn_later_use.cpp
  cpp2v -v -check-types -o warn_later_use_17_cpp.v warn_later_use.cpp -- -std=c++17 -Wsign-compare 2>&1 | sed 's/^ *[0-9]* | //'
  $TESTCASE_ROOT/warn_later_use.cpp:3:53: warning: comparison of integers of different signs: 'int' and 'unsigned int'
    W(const W &) { T a = -1; unsigned b = 0; (void)(a < b); }
                                                    ~ ^ ~
  $TESTCASE_ROOT/warn_later_use.cpp:5:8: note: in instantiation of member function 'W<int>::W' requested here
  struct X { W<int> w; };
         ^
  1 warning generated.
  rocq c -w -notation-overridden -w -notation-incompatible-prefix warn_later_use_17_cpp.v

[Impl] is incomplete at [X], and complete when [f] destroys [X].  The
program is valid, and [D<Impl>::operator()] must have its body.

  $ check_cpp2v pimpl.cpp
  cpp2v -v -check-types -o pimpl_17_cpp.v pimpl.cpp -- -std=c++17 2>&1 | sed 's/^ *[0-9]* | //'
  rocq c -w -notation-overridden -w -notation-incompatible-prefix pimpl_17_cpp.v
  $ rocq c pimpl_check.v

The definition of [X]'s copy constructor fails, so cpp2v forgets
[G<int>]'s copy constructor, which clang instantiated for it.  [Y]'s copy
constructor needs it, so clang instantiates it again, with new local
declarations.  cpp2v must not print the local declarations of the first
instantiation, but it must keep the closure type of its lambda: [call] has a
specialization for it.

  $ check_cpp2v reinstantiate.cpp
  cpp2v -v -check-types -o reinstantiate_17_cpp.v reinstantiate.cpp -- -std=c++17 2>&1 | sed 's/^ *[0-9]* | //'
  rocq c -w -notation-overridden -w -notation-incompatible-prefix reinstantiate_17_cpp.v
  $ rocq c reinstantiate_check.v

The definition of [X1]'s copy constructor fails when clang resolves the
exception specification of [Z<Impl>]'s copy constructor.  cpp2v undoes this
resolution.  Otherwise clang does not report the error again, and the
definition of [X2]'s copy constructor succeeds, although it is ill-formed.
  $ check_cpp2v spec_resolution.cpp
  cpp2v -v -check-types -o spec_resolution_17_cpp.v spec_resolution.cpp -- -std=c++17 2>&1 | sed 's/^ *[0-9]* | //'
  rocq c -w -notation-overridden -w -notation-incompatible-prefix spec_resolution_17_cpp.v
  $ rocq c spec_resolution_check.v

The definition of [X]'s copy constructor defines [Y]'s copy constructor,
which clang did not declare before.  Then the instantiation of [W<int>]'s
copy constructor fails.  cpp2v undoes the definition of [Y]'s copy
constructor too: it calls [W<int>]'s copy constructor, so it is ill-formed.
  $ check_cpp2v nested_definition.cpp
  cpp2v -v -check-types -o nested_definition_17_cpp.v nested_definition.cpp -- -std=c++17 2>&1 | sed 's/^ *[0-9]* | //'
  rocq c -w -notation-overridden -w -notation-incompatible-prefix nested_definition_17_cpp.v
  $ rocq c nested_definition_check.v

SkyLabsAI/BRiCk#632: the unused defaulted members of a class with a member
of an incomplete type.  Clang accepts these files, and so must cpp2v.  The
definitions of the move constructor, the move assignment, the destructor and
the default constructor are ill-formed, because [Element] and [Camera] stay
incomplete.
  $ check_cpp2v incomplete_move.cpp
  cpp2v -v -check-types -o incomplete_move_17_cpp.v incomplete_move.cpp -- -std=c++17 2>&1 | sed 's/^ *[0-9]* | //'
  rocq c -w -notation-overridden -w -notation-incompatible-prefix incomplete_move_17_cpp.v
  $ check_cpp2v incomplete_move_assign.cpp
  cpp2v -v -check-types -o incomplete_move_assign_17_cpp.v incomplete_move_assign.cpp -- -std=c++17 2>&1 | sed 's/^ *[0-9]* | //'
  rocq c -w -notation-overridden -w -notation-incompatible-prefix incomplete_move_assign_17_cpp.v
  $ check_cpp2v incomplete_dtor.cpp
  cpp2v -v -check-types -o incomplete_dtor_17_cpp.v incomplete_dtor.cpp -- -std=c++17 2>&1 | sed 's/^ *[0-9]* | //'
  rocq c -w -notation-overridden -w -notation-incompatible-prefix incomplete_dtor_17_cpp.v
  $ check_cpp2v incomplete_default_ctor.cpp
  cpp2v -v -check-types -o incomplete_default_ctor_17_cpp.v incomplete_default_ctor.cpp -- -std=c++17 2>&1 | sed 's/^ *[0-9]* | //'
  rocq c -w -notation-overridden -w -notation-incompatible-prefix incomplete_default_ctor_17_cpp.v

[NodeTemplate] is complete at the end of the translation unit, so the default
constructor of [Sequence] is valid.  The output does not type-check because
of SkyLabsAI/BRiCk#659, so only run cpp2v.
  $ cpp2v_command -o incomplete_later.v incomplete_later.cpp -- -std=c++17
