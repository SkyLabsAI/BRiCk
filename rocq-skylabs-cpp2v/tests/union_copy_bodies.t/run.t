  $ setup_project

Compiling the C++ code, use "make Q=" for debugging.
  $ make 2> /dev/null

Compiling the generated Coq files.
  $ dune build
       = [("U::operator=(U&&)"%cpp_name, "Defaulted");
          ("U::operator=(const U&)"%cpp_name, "Defaulted");
          ("U::U(U&&)"%cpp_name, "Defaulted");
          ("U::U(const U&)"%cpp_name, "Defaulted");
          ("U::U()"%cpp_name, "CompilerProvided")]
       : list (obj_name * string)
       = [("N::operator=(N&&)"%cpp_name, "none");
          ("N::operator=(const N&)"%cpp_name, "none");
          ("N::N(N&&)"%cpp_name, "none"); ("N::N(const N&)"%cpp_name, "none");
          ("N::N()"%cpp_name, "CompilerProvided")]
       : list (obj_name * string)
       = [("K::K(K&&)"%cpp_name, "Defaulted");
          ("K::K(const K&)"%cpp_name, "Defaulted")]
       : list (obj_name * string)
       = [("R::R(R&&)"%cpp_name, "Defaulted");
          ("R::R(const R&)"%cpp_name, "Defaulted")]
       : list (obj_name * string)
       = [("A::A(A&&)"%cpp_name, "none"); ("A::A(const A&)"%cpp_name, "none");
          ("A::A()"%cpp_name, "CompilerProvided")]
       : list (obj_name * string)
       = [("Q::Q(Q&&)"%cpp_name, "none"); ("Q::Q(const Q&)"%cpp_name, "none")]
       : list (obj_name * string)
       = [("N2::operator=(N2&&)"%cpp_name, "none");
          ("N2::operator=(const N2&)"%cpp_name, "none");
          ("N2::N2(N2&&)"%cpp_name, "none");
          ("N2::N2(const N2&)"%cpp_name, "none");
          ("N2::N2()"%cpp_name, "CompilerProvided")]
       : list (obj_name * string)
  Success!
