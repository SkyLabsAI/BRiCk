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
