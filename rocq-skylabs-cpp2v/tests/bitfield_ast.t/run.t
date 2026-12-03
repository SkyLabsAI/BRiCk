  $ setup_project

Compiling the C++ code, use "make Q=" for debugging.
  $ make 2> /dev/null
  $ ls *.v | wc -l | sed -e 's/ //g'
  3

Compiling the generated Coq files.
  $ dune build
       = Some
           [(Nid "a", Some 3%N); (Nid "b", Some 5%N); (
            Nid "u", Some 4%N); (Nid "plain", None); (
            Nid "c", Some 2%N); (Nanon 5, Some 0%N); (
            Nid "d", Some 4%N); (Nanon 7, Some 3%N); (
            Nid "e", Some 1%N)]
       : option (list (field_name * option N))
       = inl
           (Some
              [("a"%pstring,
                {|
                  bf_run := "a";
                  bf_width := 3;
                  bf_signed := Signed;
                  bf_type := "int"
                |});
               ("b"%pstring,
                {|
                  bf_run := "a";
                  bf_width := 5;
                  bf_signed := Signed;
                  bf_type := "int"
                |});
               ("u"%pstring,
                {|
                  bf_run := "a";
                  bf_width := 4;
                  bf_signed := Unsigned;
                  bf_type := "unsigned int"
                |});
               ("c"%pstring,
                {|
                  bf_run := "c";
                  bf_width := 2;
                  bf_signed := Signed;
                  bf_type := "int"
                |});
               ("d"%pstring,
                {|
                  bf_run := "d";
                  bf_width := 4;
                  bf_signed := Signed;
                  bf_type := "int"
                |});
               ("e"%pstring,
                {|
                  bf_run := "d";
                  bf_width := 1;
                  bf_signed := Signed;
                  bf_type := "int"
                |})])
       : option (list (ident * BitfieldInfo)) + option PrimString.string
       = inr (Some "this kind of bit-field is not supported"%pstring)
       : option (list (ident * BitfieldInfo)) + option PrimString.string
       = inr (Some "this kind of bit-field is not supported"%pstring)
       : option (list (ident * BitfieldInfo)) + option PrimString.string
       = inl
           (Some
              [("f"%pstring,
                {|
                  bf_run := "f";
                  bf_width := 3;
                  bf_signed := Signed;
                  bf_type := "int"
                |});
               ("g"%pstring,
                {|
                  bf_run := "g";
                  bf_width := 2;
                  bf_signed := Signed;
                  bf_type := "int"
                |})])
       : option (list (ident * BitfieldInfo)) + option PrimString.string
       = inl
           (Some
              [("a"%pstring,
                {|
                  bf_run := "a";
                  bf_width := 3;
                  bf_signed := Signed;
                  bf_type := "int"
                |})])
       : option (list (ident * BitfieldInfo)) + option PrimString.string
       = inr (Some "bit-fields of unions are not supported"%pstring)
       : option (list (ident * BitfieldInfo)) + option PrimString.string
       = Some
           (Sseq
              [Sreturn
                 (Some
                    (Ecast Cl2r_bitfield
                       (Ebitfield false (Evar "s" "const S&") "a" "int")))])
       : option Stmt
       = Some
           (Sseq
              [Sreturn
                 (Some
                    (Ecast Cl2r_bitfield
                       (Ebitfield true (Ecast Cl2r (Evar "p" "const S*")) "u"
                          "unsigned int")))])
       : option Stmt
       = Some
           (Sseq
              [Sexpr
                 (Ebf_assign (Ebitfield false (Evar "s" "S&") "a" "int")
                    (Ecast Cl2r (Evar "v" "int")) "int")])
       : option Stmt
       = Some
           (Sseq
              [Sexpr
                 (Ebf_assign_op Badd
                    (Ebitfield false (Evar "s" "S&") "b" "int") 
                    (Eint 3 "int") "int")])
       : option Stmt
       = Some
           (Sseq
              [Sreturn
                 (Some
                    (Ecast Cl2r_bitfield
                       (Ebf_preinc (Ebitfield false (Evar "s" "S&") "a" "int")
                          "int")))])
       : option Stmt
       = Some
           (Sseq
              [Sreturn
                 (Some
                    (Ebf_postinc (Ebitfield false (Evar "s" "S&") "a" "int")
                       "int"))])
       : option Stmt
       = Some
           (Sseq
              [Sexpr
                 (Ebf_assign
                    (Ebf_comma (Evar "x" "int")
                       (Ebitfield false (Evar "s" "S&") "a" "int"))
                    (Eint 1 "int") "int")])
       : option Stmt
       = Some
           (Sseq
              [Sexpr
                 (Ebf_assign
                    (Ebf_assign (Ebitfield false (Evar "s" "S&") "a" "int")
                       (Eint 1 "int") "int")
                    (Eint 2 "int") "int")])
       : option Stmt
       = Some
           (Sseq
              [Sreturn
                 (Some
                    (Ecast Cl2r_bitfield
                       (Ebf_if (Ecast Cl2r (Evar "c" "bool"))
                          (Ebitfield false (Evar "s" "S&") "a" "int")
                          (Ebf_glvalue (Evar "x" "int&")) "int&")))])
       : option Stmt
       = Some
           (Sseq
              [Sexpr
                 (Ebf_assign
                    (Ebf_if (Ecast Cl2r (Evar "c" "bool"))
                       (Ebitfield false (Evar "s" "S&") "a" "int")
                       (Ebf_glvalue (Evar "x" "int&")) "int&")
                    (Eint 9 "int") "int")])
       : option Stmt
       = Some (Sseq [Sexpr (Ebitfield false (Evar "s" "S&") "a" "int")])
       : option Stmt
       = Some
           (Sseq
              [Sreturn
                 (Some
                    (Ebinop Badd
                       (Ebinop Badd
                          (Ecast Cl2r_bitfield
                             (Ebitfield false (Evar "b" "Bad&") "x" "int"))
                          (Ecast Cl2r_bitfield
                             (Ebitfield false (Evar "b" "Bad&") "m" "int"))
                          "int")
                       (Ecast (Cintegral "int")
                          (Ecast Cl2r_bitfield
                             (Ebitfield false (Evar "b" "Bad&") "ok"
                                "unsigned int")))
                       "int"))])
       : option Stmt
       = Some
           (Sseq
              [Sreturn
                 (Some
                    (Ecast Cl2r_bitfield
                       (Ebitfield false (Evar "u" "U&") "lo" "unsigned int")))])
       : option Stmt
       = Some
           (Sseq
              [Sexpr
                 (Ebf_assign (Ebitfield false (Evar "x" "Aligned&") "a" "int")
                    (Eint 1 "int") "int");
               Sexpr
                 (Ebf_assign_op Badd
                    (Ebitfield false (Evar "x" "Aligned&") "a" "int")
                    (Eint 2 "int") "int");
               Sexpr
                 (Ebf_preinc (Ebitfield false (Evar "x" "Aligned&") "a" "int")
                    "int");
               Sexpr
                 (Ebf_postdec (Ebitfield false (Evar "x" "Aligned&") "a" "int")
                    "int");
               Sexpr
                 (Ebf_assign
                    (Ebf_if (Ecast Cl2r (Evar "c" "bool"))
                       (Ebitfield false (Evar "x" "Aligned&") "a" "int")
                       (Ebitfield false (Evar "y" "Aligned&") "a" "int") "int&")
                    (Eint 3 "int") "int");
               Sreturn
                 (Some
                    (Ecast Cl2r_bitfield
                       (Ebitfield false (Evar "x" "Aligned&") "a" "int")))])
       : option Stmt
       = []
       : check.M
       = Some
           (Sseq
              [Sexpr
                 (Ebf_andclean
                    (Ebf_assign (Ebitfield false (Evar "s" "S&") "a" "int")
                       (Ecast Cl2r
                          (Emember false
                             (Ematerialize_temp
                                (Ecall
                                   (Ecast Cfun2ptr (Eglobal "mk_tmp()" "Tmp()"))
                                   [])
                                Xvalue)
                             (Nid "v") false "int"))
                       "int"))])
       : option Stmt
       = Some
           (Sseq
              [Sreturn
                 (Some
                    (Eandclean
                       (Ecast Cl2r_bitfield
                          (Ebf_assign
                             (Ebitfield false (Evar "s" "S&") "a" "int")
                             (Ecast Cl2r
                                (Emember false
                                   (Ematerialize_temp
                                      (Ecall
                                         (Ecast Cfun2ptr
                                            (Eglobal "mk_tmp()" "Tmp()"))
                                         [])
                                      Xvalue)
                                   (Nid "v") false "int"))
                             "int"))))])
       : option Stmt
