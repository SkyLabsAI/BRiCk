cpp2v prints the variables with ordered initialization in definition order
([Dinit_order]). It leaves out static locals, thread_local and inline
variables, template specializations (also explicit ones), and variables with
init_priority or a weak definition.

  $ CRAM_CPP2VFLAGS=--no-sharing check_cpp2v test.cpp
  cpp2v -v -check-types -o test_17_cpp.v test.cpp --no-sharing -- -std=c++17 2>&1 | sed 's/^ *[0-9]* | //'
  rocq c -w -notation-overridden -w -notation-incompatible-prefix test_17_cpp.v
  $ grep Dinit_order test_17_cpp.v | grep -o '(Nid "[^"]*")) ::' | sed 's/(Nid "\(.*\)")) ::/\1/' > chain
  $ cat chain
  a
  b
  m
  anon
  st
  c_var
  d
  zero
  k
  e

The native program prints the order in which Clang initializes the
variables. The variables of the chain that it prints (not zero and k, which
have static initialization only) are in the order of the chain.

  $ clang++ -std=c++17 -DNATIVE_ORACLE test.cpp -o native
  $ ./native > order
  $ cat order
  prio
  i
  inl
  t
  vt
  a
  b
  vt_char
  m
  anon
  st
  c_var
  weak_var
  d
  e
  local
  tls
  $ grep -x -F -f order chain > chain_dynamic
  $ grep -x -F -f chain order | diff - chain_dynamic && echo same order
  same order
