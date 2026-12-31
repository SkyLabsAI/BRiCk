A member function with an explicit object parameter has the type of an ordinary
function, and its first parameter is the object. cpp2v prints it like a static
member function, and prints its calls as calls of a function. The type checker
compares the declarations with the calls.

  $ cpp2v_command -check-types -o test_cpp.v test.cpp -- -std=c++23 2>cpp2v.log
  $ rocq c $CHECK_CPP2V_ROCQC_ARGS -Q . test test_cpp.v

`return x;` is elidable also if the conversion of <<x>> calls a function with an
explicit object parameter.
  $ grep -c 'Sreturn_nrvo' test_cpp.v
  2

A lambda can capture a copy of the object. Before Clang 22 there is nothing to
check: see [by_copy.cpp].
  $ cpp2v_command -check-types -o by_copy_cpp.v by_copy.cpp -- -std=c++23 2>cpp2v.log
  $ rocq c $CHECK_CPP2V_ROCQC_ARGS -Q . test by_copy_cpp.v
  $ grep -q clang_too_old by_copy_cpp.v || rocq c $CHECK_CPP2V_ROCQC_ARGS -Q . test by_copy_check.v

An operator is a call of a function. All the operands are arguments.
  $ grep -c 'Eoperator_member_call' test_cpp.v
  0
  [1]

cpp2v prints the templates too.
  $ cpp2v_command -o all_cpp.v --templates templates_cpp.v test.cpp -- -std=c++23 2>cpp2v.log
  $ rocq c $CHECK_CPP2V_ROCQC_ARGS -Q . test templates_cpp.v

The names of two functions that differ only in <<this>> are different, also in
two units that use one of them each.
  $ cpp2v_command -check-types -o implicit_cpp.v implicit.cpp -- -std=c++23
  $ cpp2v_command -check-types -o explicit_cpp.v explicit.cpp -- -std=c++23
  $ rocq c $CHECK_CPP2V_ROCQC_ARGS -Q . test implicit_cpp.v
  $ rocq c $CHECK_CPP2V_ROCQC_ARGS -Q . test explicit_cpp.v

  $ rocq c $CHECK_CPP2V_ROCQC_ARGS -Q . test check.v
       = [("derived()::@0::operator()<overload<...<derived()::@0, derived()::@1>>>(this overload<...<derived()::@0, derived()::@1>>, int)"%cpp_name,
           Sseq
             [Sreturn
                (Some
                   (Ecast Cl2r
                      (Emember false
                         (Ecast (Cderived2base [] "derived()::@0&")
                            (Evar "self"
                               "overload<...<derived()::@0, derived()::@1>>"))
                         (Nid "k") false "int")))]);
          ("S::captures()::@4::operator()<S::captures()::@4>(this S::captures()::@4&)::@0::operator()<S::captures()::@4::operator()<S::captures()::@4>(this S::captures()::@4&)::@0>(this S::captures()::@4::operator()<S::captures()::@4>(this S::captures()::@4&)::@0)"%cpp_name,
           Sseq
             [Sreturn
                (Some
                   (Ecast Cl2r
                      (Emember false
                         (Evar ".object"
                            "S::captures()::@4::operator()<S::captures()::@4>(this S::captures()::@4&)::@0")
                         (Nid "x") false "int&")))]);
          ("S::captures()::@0::operator()<S::captures()::@0>(this S::captures()::@0, int)"%cpp_name,
           Sseq
             [Sreturn
                (Some
                   (Ebinop Badd
                      (Ebinop Badd
                         (Ecast Cl2r
                            (Emember false (Evar "self" "S::captures()::@0")
                               (Nid "x") false "int"))
                         (Ecast Cl2r
                            (Emember false (Evar "self" "S::captures()::@0")
                               (Nid "y") false "int&"))
                         "int")
                      (Ecast Cl2r (Evar "n" "int")) "int"))]);
          ("S::captures()::@3::operator()<S::captures()::@3&>(this S::captures()::@3&)"%cpp_name,
           Sseq
             [Sreturn
                (Some
                   (Ecast Cl2r
                      (Emember true
                         (Ecast Cl2r
                            (Emember false (Evar "self" "S::captures()::@3&")
                               (Nid ".this") false "S*"))
                         (Nid "m") false "int")))]);
          ("S::captures()::@4::operator()<S::captures()::@4>(this S::captures()::@4&)"%cpp_name,
           Sseq
             [Sreturn
                (Some
                   (Eoperator_call OOCall
                      (operator_impl.Func
                         "S::captures()::@4::operator()<S::captures()::@4>(this S::captures()::@4&)::@0::operator()<S::captures()::@4::operator()<S::captures()::@4>(this S::captures()::@4&)::@0>(this S::captures()::@4::operator()<S::captures()::@4>(this S::captures()::@4&)::@0)"%cpp_name
                         "int(S::captures()::@4::operator()<S::captures()::@4>(this S::captures()::@4&)::@0)"%cpp_type)
                      [Elambda
                         "S::captures()::@4::operator()<S::captures()::@4>(this S::captures()::@4&)::@0"
                         [Emember false (Evar "self" "S::captures()::@4&")
                            (Nid "x") false "int"]]))]);
          ("hidden()::@b::operator()<hidden()::@b, hidden()::@b>(this hidden()::@b&, hidden()::@b&)"%cpp_name,
           Sseq
             [Sexpr
                (Eassign
                   (Emember false (Evar ".self" "hidden()::@b&") 
                      (Nid "x") false "int")
                   (Eint 2 "int") "int");
              Sseq
                [Sdecl
                   [Dvar "self" "hidden()::@b&"
                      (Some (Evar "other" "hidden()::@b&"))];
                 Sreturn
                   (Some
                      (Ecast Cl2r
                         (Emember false (Evar ".self" "hidden()::@b&")
                            (Nid "x") false "int")))]]);
          ("virtual_base()::@0::operator()<indirect<virtual_base()::@0>>(this const indirect<virtual_base()::@0>&)"%cpp_name,
           Sseq
             [Sreturn
                (Some
                   (Ecast Cl2r
                      (Emember false
                         (Ecast (Cderived2vbase "const virtual_base()::@0&")
                            (Evar "self" "const indirect<virtual_base()::@0>&"))
                         (Nid "k") false "int")))]);
          ("derived()::@1::operator()<overload<...<derived()::@0, derived()::@1>>>(this const overload<...<derived()::@0, derived()::@1>>&, long)"%cpp_name,
           Sseq
             [Sreturn
                (Some
                   (Ecast Cl2r
                      (Emember false
                         (Ecast (Cderived2base [] "const derived()::@1&")
                            (Evar "self"
                               "const overload<...<derived()::@0, derived()::@1>>&"))
                         (Nid "k") false "int&")))]);
          ("binding()::@0::operator()<binding()::@0>(this const binding()::@0&)"%cpp_name,
           Sseq
             [Sdecl
                [Ddecompose
                   (Eexplicit_cast cast_style.functional "binding()::P"
                      (Ecast (Cnoop "binding()::P")
                         (Einitlist
                            [Ecast Cl2r
                               (Emember false
                                  (Evar ".object" "const binding()::@0&")
                                  (Nid "x") false "int");
                             Eint 2 "int"]
                            None "binding()::P")))
                   "#0"
                   [Bbind "u" "int"
                      (Emember false (Evar "#0" "binding()::P") 
                         (Nid "u") false "int");
                    Bbind "v" "int"
                      (Emember false (Evar "#0" "binding()::P") 
                         (Nid "v") false "int")]];
              Sreturn
                (Some
                   (Ebinop Badd
                      (Ebinop Badd (Ecast Cl2r (Evar "u" "int"))
                         (Ecast Cl2r (Evar "v" "int")) "int")
                      (Ecast Cl2r
                         (Emember false (Evar ".object" "const binding()::@0&")
                            (Nid "x") false "int"))
                      "int"))]);
          ("S::captures()::@1::operator()<S::captures()::@1>(this const S::captures()::@1&, int)"%cpp_name,
           Sseq
             [Sreturn
                (Some
                   (Eif
                      (Ebinop Beq (Ecast Cl2r (Evar "n" "int")) 
                         (Eint 0 "int") "bool")
                      (Ecast Cl2r
                         (Emember false
                            (Evar "self" "const S::captures()::@1&") 
                            (Nid "x") false "int"))
                      (Eoperator_call OOCall
                         (operator_impl.Func
                            "S::captures()::@1::operator()<S::captures()::@1>(this const S::captures()::@1&, int)"%cpp_name
                            "int(const S::captures()::@1&, int)"%cpp_type)
                         [Evar "self" "const S::captures()::@1&";
                          Ebinop Bsub (Ecast Cl2r (Evar "n" "int"))
                            (Eint 1 "int") "int"])
                      "int"))]);
          ("S::captures()::@2::operator()<S::captures()::@2>(this const S::captures()::@2&)"%cpp_name,
           Sseq
             [Sreturn
                (Some
                   (Ecast Cl2r
                      (Emember false
                         (Evar ".object" "const S::captures()::@2&") 
                         (Nid "x") false "int")))])]
       : list (name * Stmt)
