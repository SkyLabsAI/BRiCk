cpp2v prints `try B catch ... H` as `Stry` with its handlers, `throw e` as
`Ethrow`, and `throw;` as `Erethrow`. The program logic has no rule for
`throw`; its rule for `try` uses the try-block only. test.v checks the printed
forms and the verdicts of the report of `supported.v`.

  $ setup_project
  $ cpp2v -check-types -o test_cpp.v test.cpp -- -std=c++17

No `try` or `throw` is printed as an unsupported statement or expression.

  $ grep -Eo '(Sunsupported|Eunsupported) "[^"]*"' test_cpp.v
  [1]

  $ dune build
       = Some
           (Sseq
              [Sdecl [Dvar "y" "int" (Some (Eint 0 "int"))];
               Stry false
                 (Sseq
                    [Sexpr
                       (Eassign (Evar "y" "int")
                          (Ebinop Bmul (Ecast Cl2r (Evar "x" "int"))
                             (Eint 2 "int") "int")
                          "int")])
                 [Hcatch (Some "e"%pstring) "int"%cpp_type None
                    (Sseq
                       [Sexpr
                          (Eassign (Evar "y" "int")
                             (Ecast Cl2r (Evar "e" "int")) "int")]);
                  Hcatch None "const char*"%cpp_type None
                    (Sseq
                       [Sexpr
                          (Eassign (Evar "y" "int")
                             (Eunop Uminus (Eint 2 "int") "int") "int")]);
                  Hcatch_all
                    (Sseq
                       [Sexpr
                          (Eassign (Evar "y" "int")
                             (Eunop Uminus (Eint 1 "int") "int") "int")])];
               Sreturn (Some (Ecast Cl2r (Evar "y" "int")))])
       : option Stmt
       = Some
           (Sseq
              [Sdecl [Dvar "y" "int" (Some (Eint 0 "int"))];
               Stry false
                 (Sseq
                    [Stry false
                       (Sseq
                          [Sexpr
                             (Eassign (Evar "y" "int")
                                (Ebinop Badd (Ecast Cl2r (Evar "x" "int"))
                                   (Eint 1 "int") "int")
                                "int")])
                       [Hcatch_all
                          (Sseq
                             [Sexpr
                                (Eassign (Evar "y" "int")
                                   (Eunop Uminus (Eint 1 "int") "int") "int")])];
                     Sexpr
                       (Eassign (Evar "y" "int")
                          (Ebinop Badd (Ecast Cl2r (Evar "y" "int"))
                             (Eint 1 "int") "int")
                          "int")])
                 [Hcatch_all
                    (Sseq
                       [Stry false
                          (Sseq
                             [Sexpr
                                (Eassign (Evar "y" "int")
                                   (Eunop Uminus (Eint 2 "int") "int") "int")])
                          [Hcatch_all
                             (Sseq
                                [Sexpr
                                   (Eassign (Evar "y" "int")
                                      (Eunop Uminus (Eint 3 "int") "int") "int")])]])];
               Sreturn (Some (Ecast Cl2r (Evar "y" "int")))])
       : option Stmt
       = Some
           (Sseq
              [Stry false
                 (Sseq
                    [Sexpr
                       (Eandclean
                          (Ethrow "D" None (Econstructor "D::D()" [] "D")))])
                 [Hcatch (Some "d"%pstring) "D&"%cpp_type None
                    (Sseq
                       [Sreturn
                          (Some
                             (Ecast Cl2r
                                (Emember false
                                   (Ecast (Cderived2base [] "E&")
                                      (Evar "d" "D&"))
                                   (Nid "code") false "int")))]);
                  Hcatch (Some "e"%pstring) "const E&"%cpp_type None
                    (Sseq
                       [Sreturn
                          (Some
                             (Ecast Cl2r
                                (Emember false (Evar "e" "const E&")
                                   (Nid "code") false "int")))])];
               Sreturn (Some (Eint 0 "int"))])
       : option Stmt
       = Some
           (Sseq
              [Stry false
                 (Sseq
                    [Sexpr
                       (Eandclean
                          (Ethrow "D" None (Econstructor "D::D()" [] "D")))])
                 [Hcatch (Some "e"%pstring) "E"%cpp_type
                    (Some
                       (Econstructor "E::E(const E&)"
                          [Ecast (Cnoop "const E&") (Eopaque_ref 0 "E&")] "E"))
                    (Sseq
                       [Sreturn
                          (Some
                             (Ecast Cl2r
                                (Emember false (Evar "e" "E") 
                                   (Nid "code") false "int")))]);
                  Hcatch None "const T"%cpp_type
                    (Some
                       (Econstructor "T::T(const T&)"
                          [Ecast (Cnoop "const T&") (Eopaque_ref 0 "T&")]
                          "const T"))
                    (Sseq [Sreturn (Some (Eint 1 "int"))])];
               Sreturn (Some (Eint 0 "int"))])
       : option Stmt
       = Some
           (Stry true
              (Sseq
                 [Sreturn
                    (Some
                       (Ebinop Badd (Ecast Cl2r (Evar "x" "int"))
                          (Eint 1 "int") "int"))])
              [Hcatch_all
                 (Sseq [Sreturn (Some (Eunop Uminus (Eint 1 "int") "int"))])])
       : option Stmt
       = Some
           (Stry true
              (Sseq
                 [Sexpr
                    (Eassign_op Badd
                       (Emember true (Ethis "S*") (Nid "v") false "int")
                       (Eint 1 "int") "int")])
              [Hcatch_all (Sseq [])])
       : option Stmt
       = Some
           (Stry true
              (Sseq
                 [Sexpr
                    (Eassign (Emember true (Ethis "S*") (Nid "v") false "int")
                       (Eint 0 "int") "int")])
              [Hcatch_all (Sseq [])])
       : option Stmt
       = Some
           (Stry true
              (Sseq
                 [Sreturn
                    (Some
                       (Ecast Cl2r
                          (Emember true (Ethis "S*") (Nid "v") false "int")))])
              [Hcatch_all (Sseq [Sreturn (Some (Eint 0 "int"))])])
       : option Stmt
       = Some
           (Sseq
              [Stry true
                 (Sseq
                    [Sexpr
                       (Ecall (Ecast Cfun2ptr (Eglobal "use_s()" "void()")) [])])
                 [Hcatch_all (Sseq [])];
               Sreturn (Some (Eint 0 "int"))])
       : option Stmt
       = Some
           (Sseq
              [Stry false
                 (Sseq
                    [Sif None None
                       (Ebinop Blt (Ecast Cl2r (Evar "x" "int")) 
                          (Eint 0 "int") "bool")
                       (Sexpr (Ethrow "int" None (Ecast Cl2r (Evar "x" "int"))))
                       (Sseq []);
                     Sreturn (Some (Ecast Cl2r (Evar "x" "int")))])
                 [Hcatch (Some "e"%pstring) "int"%cpp_type None
                    (Sseq
                       [Sreturn
                          (Some
                             (Eunop Uminus (Ecast Cl2r (Evar "e" "int")) "int"))])]])
       : option Stmt
       = Some
           (Sseq
              [Sseq
                 [Sif None None
                    (Ebinop Blt (Ecast Cl2r (Evar "x" "int")) 
                       (Eint 0 "int") "bool")
                    (Sexpr
                       (Ethrow "int" None
                          (Ecast Cl2r (Ecast (Cnoop "int&&") (Evar "x" "int")))))
                    (Sseq []);
                  Sreturn (Some (Ecast Cl2r (Evar "x" "int")))]])
       : option Stmt
       = Some
           (Sseq
              [Sexpr
                 (Ethrow "int" None
                    (Ecast Cl2r (Ecast (Cnoop "int&&") (Evar "x" "int"))))])
       : option Stmt
       = Some
           (Sseq
              [Sexpr
                 (Eandclean
                    (Ethrow "E" None
                       (Eexplicit_cast cast_style.functional "E"
                          (Ecast (Cctor "E")
                             (Econstructor "E::E(int)" [Eint 1 "int"] "E")))))])
       : option Stmt
       = Some
           (Sseq
              [Sdecl
                 [Dvar "e" "E"
                    (Some (Econstructor "E::E(int)" [Eint 1 "int"] "E"))];
               Sexpr
                 (Ethrow "E" (Some "e"%pstring)
                    (Econstructor "E::E(E&&)"
                       [Ecast (Cnoop "E&&") (Evar "e" "E")] "E"))])
       : option Stmt
       = Some
           (Sseq
              [Sexpr
                 (Ethrow "E" None
                    (Econstructor "E::E(E&&)"
                       [Ecast (Cnoop "E&&") (Evar "e" "E")] "E"))])
       : option Stmt
       = Some
           (Sseq
              [Sdecl
                 [Dvar "e" "E"
                    (Some (Econstructor "E::E(int)" [Eint 1 "int"] "E"))];
               Stry false
                 (Sseq
                    [Sexpr
                       (Ethrow "E" None
                          (Econstructor "E::E(const E&)"
                             [Ecast (Cnoop "const E&") (Evar "e" "E")] "E"))])
                 [Hcatch_all (Sseq [])]])
       : option Stmt
       = Some
           (Sseq
              [Sdecl [Dvar "t" "T" (Some (Einitlist [Eint 1 "int"] None "T"))];
               Sexpr
                 (Ethrow "T" (Some "t"%pstring)
                    (Econstructor "T::T(T&&)"
                       [Ecast (Cnoop "T&&") (Evar "t" "T")] "T"))])
       : option Stmt
       = Some
           (Sseq
              [Sexpr
                 (Ethrow "const char*" None
                    (Ecast Carray2ptr
                       (Estring
                          {|
                            literal_string.bytes := "message";
                            literal_string.bytes_per_char := 1
                          |} "char")))])
       : option Stmt
       = Some
           (Sseq
              [Sreturn
                 (Some
                    (Ecast Cl2r
                       (Eif
                          (Ebinop Blt (Ecast Cl2r (Evar "x" "int"))
                             (Eint 0 "int") "bool")
                          (Ethrow "int" None
                             (Ecast Cl2r
                                (Ecast (Cnoop "int&&") (Evar "x" "int"))))
                          (Evar "x" "int") "int&")))])
       : option Stmt
       = Some
           (Sseq
              [Stry false (Sseq [Sexpr (Ethrow "int" None (Eint 1 "int"))])
                 [Hcatch_all (Sseq [Sexpr Erethrow])]])
       : option Stmt
       = Some
           (Sseq
              [Sreturn
                 (Some
                    (Enew
                       ("operator new(unsigned long)"%cpp_name,
                        "void*(unsigned long)"%cpp_type)
                       [] (new_form.Allocating false) "E" None
                       (Some (Econstructor "E::E(int)" [Eint 1 "int"] "E"))
                       (Some
                          {|
                            new_cleanup.fn :=
                              ("operator delete(void*, unsigned long)"%cpp_name,
                               "void(void*, unsigned long)"%cpp_type);
                            new_cleanup.pass_size := true;
                            new_cleanup.pass_align := false
                          |})))])
       : option Stmt
       = Some
           (Sseq
              [Sreturn
                 (Some
                    (Enew
                       ("P::operator new(unsigned long, int)"%cpp_name,
                        "void*(unsigned long, int)"%cpp_type)
                       [Eint 2 "int"] (new_form.Allocating false) "P" None
                       (Some (Econstructor "P::P(int)" [Eint 1 "int"] "P"))
                       (Some
                          {|
                            new_cleanup.fn :=
                              ("P::operator delete(void*, int)"%cpp_name,
                               "void(void*, int)"%cpp_type);
                            new_cleanup.pass_size := false;
                            new_cleanup.pass_align := false
                          |})))])
       : option Stmt
       = [("try_add_one(int)"%pstring, "partial"%pstring, [],
           ["try: the handlers are not modelled"%pstring]);
          ("ref_add_one(int)"%pstring, "supported"%pstring, [], []);
          ("try_function_block(int)"%pstring, "partial"%pstring, [],
           ["try: the handlers are not modelled"%pstring]);
          ("S::S(int)"%pstring, "partial"%pstring, [],
           ["try: the handlers are not modelled"%pstring]);
          ("S::S(int, long)"%pstring, "supported"%pstring, [], []);
          ("throw_int(int)"%pstring, "unsupported"%pstring,
           ["unsupported attribute: InferredNoReturn"%pstring;
            "throw-expression"%pstring],
           []);
          ("rethrow()"%pstring, "unsupported"%pstring,
           ["throw-expression"%pstring],
           ["try: the handlers are not modelled"%pstring]);
          ("value_handlers()"%pstring, "unsupported"%pstring,
           ["throw-expression"%pstring],
           ["try: the handlers are not modelled"%pstring])]
       : list
           (PrimString.string * PrimString.string * list PrimString.string *
            list PrimString.string)
