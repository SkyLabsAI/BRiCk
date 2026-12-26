A structured binding declaration with `static` has one hidden variable (an
object or a reference), and one with `thread_local` has one for each thread. It
is initialized once. `Ddecompose` makes a new object each time control passes through the
declaration, so cpp2v prints the initializer of such a declaration as
`Eunsupported`. Structured bindings with automatic storage duration keep their
initializer.

  $ cpp2v_command --check-types --no-sharing -o test_cpp.v test.cpp -- -std=c++20
  $ rocq c $CHECK_CPP2V_ROCQC_ARGS -Q . test test_cpp.v

The seven block-scope declarations with static or thread storage duration:
  $ grep -o '(Ddecompose (Eunsupported "[^"]*"' test_cpp.v
  (Ddecompose (Eunsupported "structured binding declaration with static or thread storage duration"
  (Ddecompose (Eunsupported "structured binding declaration with static or thread storage duration"
  (Ddecompose (Eunsupported "structured binding declaration with static or thread storage duration"
  (Ddecompose (Eunsupported "structured binding declaration with static or thread storage duration"
  (Ddecompose (Eunsupported "structured binding declaration with static or thread storage duration"
  (Ddecompose (Eunsupported "structured binding declaration with static or thread storage duration"
  (Ddecompose (Eunsupported "structured binding declaration with static or thread storage duration"

With the four declarations with automatic storage duration:
  $ grep -c '(Ddecompose' test_cpp.v
  11

At namespace scope, the initializers of the `thread_local` declarations, and of
the variables that hold the bindings `tt` and `tu`:
  $ grep -o '(global_init.Init (Eunsupported "[^"]*"' test_cpp.v
  (global_init.Init (Eunsupported "structured binding declaration with static or thread storage duration"
  (global_init.Init (Eunsupported "structured binding declaration with static or thread storage duration"
  (global_init.Init (Eunsupported "structured binding declaration with static or thread storage duration"
  (global_init.Init (Eunsupported "structured binding declaration with static or thread storage duration"

A use of a binding of such a declaration is `Eunsupported`. It is not the
global variable `tx` or `gx`, which does not exist, and in the function `h` it
is not the parameter `x`. The binding `gt` is different: it is a global
variable that holds the binding of a tuple-like type:
  $ grep -o 'Eaddrof (Eglobal (Nglobal (Nid "[a-z]*"))' test_cpp.v
  Eaddrof (Eglobal (Nglobal (Nid "gt"))
  $ grep -o 'Dvariable (Nglobal (Nid "[a-z]*"))' test_cpp.v
  Dvariable (Nglobal (Nid "tt"))
  Dvariable (Nglobal (Nid "tu"))
  Dvariable (Nglobal (Nid "gt"))
  Dvariable (Nglobal (Nid "gu"))
  $ grep -c 'Eglobal (Nglobal (Nid "[tg]x"))' test_cpp.v
  0
  [1]
  $ sed -n '/^ *(Dfunction (Nglobal (Nfunction function_qualifiers.N "h"/,/^ *(Dlink/p' test_cpp.v | grep -o 'Eunsupported "[^"]*"\|Evar "x"'
  Eunsupported "structured binding with static or thread storage duration"
  $ grep -o '(Eaddrof (Eunsupported "[^"]*"' test_cpp.v
  (Eaddrof (Eunsupported "structured binding with static or thread storage duration"
  (Eaddrof (Eunsupported "structured binding with static or thread storage duration"
  (Eaddrof (Eunsupported "structured binding with static or thread storage duration"
