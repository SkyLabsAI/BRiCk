  $ setup_project
  $ make
  $ grep -o 'Eunsupported "conversion of long double" Tlonglong' test_cpp.v
  Eunsupported "conversion of long double" Tlonglong
  $ dune build
