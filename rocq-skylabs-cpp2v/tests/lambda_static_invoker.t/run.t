  $ setup_project

Compiling the C++ code, use "make Q=" for debugging.
  $ make 2> /dev/null

Compiling the generated Coq files.
  $ dune build
       = [("variadic()::@0::__invoke(int, ...)"%cpp_name,
           Some (Impl (Sunsupported "static invoker of a lambda: variadic")));
          ("unused()::@0::__invoke(int)"%cpp_name, None);
          ("unnamed()::@0::__invoke(int*)"%cpp_name,
           Some
             (Impl
                (Sseq
                   [Sreturn
                      (Some
                         (Eandclean
                            (Eoperator_call OOCall
                               (operator_impl.MFunc
                                  "unnamed()::@0::operator()(int*) const"%cpp_name
                                  Direct "int(int*)"%cpp_type)
                               [Ecast (Cnoop "const unnamed()::@0&")
                                  (Ematerialize_temp
                                     (Elambda "unnamed()::@0" []) Lvalue);
                                Ecast Cl2r (Evar "#0" "int*")])))])));
          ("two()::@0::__invoke(int, const S&)"%cpp_name,
           Some
             (Impl
                (Sseq
                   [Sreturn
                      (Some
                         (Eandclean
                            (Eoperator_call OOCall
                               (operator_impl.MFunc
                                  "two()::@0::operator()(int, const S&) const"%cpp_name
                                  Direct "int(int, const S&)"%cpp_type)
                               [Ecast (Cnoop "const two()::@0&")
                                  (Ematerialize_temp 
                                     (Elambda "two()::@0" []) Lvalue);
                                Ecast Cl2r (Evar "a" "int");
                                Evar "b" "const S&"])))])));
          ("state()::@0::__invoke(int)"%cpp_name,
           Some
             (Impl
                (Sseq
                   [Sreturn
                      (Some
                         (Eandclean
                            (Eoperator_call OOCall
                               (operator_impl.MFunc
                                  "state()::@0::operator()(int) const"%cpp_name
                                  Direct "int(int)"%cpp_type)
                               [Ecast (Cnoop "const state()::@0&")
                                  (Ematerialize_temp 
                                     (Elambda "state()::@0" []) Lvalue);
                                Ecast Cl2r (Evar "n" "int")])))])));
          ("scalar()::@0::__invoke(int)"%cpp_name,
           Some
             (Impl
                (Sseq
                   [Sreturn
                      (Some
                         (Eandclean
                            (Eoperator_call OOCall
                               (operator_impl.MFunc
                                  "scalar()::@0::operator()(int) const"%cpp_name
                                  Direct "int(int)"%cpp_type)
                               [Ecast (Cnoop "const scalar()::@0&")
                                  (Ematerialize_temp
                                     (Elambda "scalar()::@0" []) Lvalue);
                                Ecast Cl2r (Evar "n" "int")])))])));
          ("rref()::@0::__invoke(int&&)"%cpp_name,
           Some
             (Impl
                (Sseq
                   [Sreturn
                      (Some
                         (Eandclean
                            (Eoperator_call OOCall
                               (operator_impl.MFunc
                                  "rref()::@0::operator()(int&&) const"%cpp_name
                                  Direct "int(int&&)"%cpp_type)
                               [Ecast (Cnoop "const rref()::@0&")
                                  (Ematerialize_temp 
                                     (Elambda "rref()::@0" []) Lvalue);
                                Eexplicit_cast cast_style.static "int&&"
                                  (Ecast (Cnoop "int&&") (Evar "n" "int&&"))])))])));
          ("ret_ref(int&)::@0::__invoke(int&)"%cpp_name,
           Some
             (Impl
                (Sseq
                   [Sreturn
                      (Some
                         (Eandclean
                            (Eoperator_call OOCall
                               (operator_impl.MFunc
                                  "ret_ref(int&)::@0::operator()(int&) const"%cpp_name
                                  Direct "int&(int&)"%cpp_type)
                               [Ecast (Cnoop "const ret_ref(int&)::@0&")
                                  (Ematerialize_temp
                                     (Elambda "ret_ref(int&)::@0" []) Lvalue);
                                Evar "n" "int&"])))])));
          ("ref()::@0::__invoke(int&)"%cpp_name,
           Some
             (Impl
                (Sseq
                   [Sexpr
                      (Eandclean
                         (Eoperator_call OOCall
                            (operator_impl.MFunc
                               "ref()::@0::operator()(int&) const"%cpp_name
                               Direct "void(int&)"%cpp_type)
                            [Ecast (Cnoop "const ref()::@0&")
                               (Ematerialize_temp (Elambda "ref()::@0" [])
                                  Lvalue);
                             Evar "n" "int&"]))])));
          ("is_noexcept()::@0::__invoke(int)"%cpp_name,
           Some
             (Impl
                (Sseq
                   [Sreturn
                      (Some
                         (Eandclean
                            (Eoperator_call OOCall
                               (operator_impl.MFunc
                                  "is_noexcept()::@0::operator()(int) const"%cpp_name
                                  Direct "int(int)"%cpp_type)
                               [Ecast (Cnoop "const is_noexcept()::@0&")
                                  (Ematerialize_temp
                                     (Elambda "is_noexcept()::@0" []) Lvalue);
                                Ecast Cl2r (Evar "n" "int")])))])));
          ("is_mutable()::@0::__invoke(int)"%cpp_name,
           Some
             (Impl
                (Sseq
                   [Sreturn
                      (Some
                         (Eandclean
                            (Eoperator_call OOCall
                               (operator_impl.MFunc
                                  "is_mutable()::@0::operator()(int)"%cpp_name
                                  Direct "int(int)"%cpp_type)
                               [Ematerialize_temp
                                  (Elambda "is_mutable()::@0" []) Lvalue;
                                Ecast Cl2r (Evar "n" "int")])))])));
          ("function_rref()::@0::__invoke(int(&&)(int))"%cpp_name,
           Some
             (Impl
                (Sunsupported
                   "static invoker of a lambda: parameter type is not supported")));
          ("class_result()::@0::__invoke(int)"%cpp_name,
           Some
             (Impl
                (Sunsupported
                   "static invoker of a lambda: return type is not supported")));
          ("class_param()::@0::__invoke(S)"%cpp_name,
           Some
             (Impl
                (Sunsupported
                   "static invoker of a lambda: parameter type is not supported")));
          ((Nfunction "generic()::@0::__invoke"
              {|
                sig_params := ["$0"%cpp_type];
                sig_arity := Ar_Definite;
                sig_quals := function_qualifiers.N;
                sig_origin := SigTemplate (Some "int"%cpp_type) [Ktype]
              |} .<< Atype "long" >>)%cpp_name,
           Some
             (Impl
                (Sseq
                   [Sreturn
                      (Some
                         (Eandclean
                            (Eoperator_call OOCall
                               (operator_impl.MFunc
                                  (Nfunction
                                     ("generic()::@0" .:: Nop OOCall)%cpp_field
                                     {|
                                       sig_params := ["$0"%cpp_type];
                                       sig_arity := Ar_Definite;
                                       sig_quals := function_qualifiers.Nc;
                                       sig_origin :=
                                         SigTemplate 
                                           (Some "int"%cpp_type) [Ktype]
                                     |} .<< Atype "long" >>)%cpp_name
                                  Direct "int(long)"%cpp_type)
                               [Ecast (Cnoop "const generic()::@0&")
                                  (Ematerialize_temp
                                     (Elambda "generic()::@0" []) Lvalue);
                                Ecast Cl2r (Evar "n" "long")])))])));
          ((Nfunction "generic()::@0::__invoke"
              {|
                sig_params := ["$0"%cpp_type];
                sig_arity := Ar_Definite;
                sig_quals := function_qualifiers.N;
                sig_origin := SigTemplate (Some "int"%cpp_type) [Ktype]
              |} .<< Atype "int" >>)%cpp_name,
           Some
             (Impl
                (Sseq
                   [Sreturn
                      (Some
                         (Eandclean
                            (Eoperator_call OOCall
                               (operator_impl.MFunc
                                  (Nfunction
                                     ("generic()::@0" .:: Nop OOCall)%cpp_field
                                     {|
                                       sig_params := ["$0"%cpp_type];
                                       sig_arity := Ar_Definite;
                                       sig_quals := function_qualifiers.Nc;
                                       sig_origin :=
                                         SigTemplate 
                                           (Some "int"%cpp_type) [Ktype]
                                     |} .<< Atype "int" >>)%cpp_name
                                  Direct "int(int)"%cpp_type)
                               [Ecast (Cnoop "const generic()::@0&")
                                  (Ematerialize_temp
                                     (Elambda "generic()::@0" []) Lvalue);
                                Ecast Cl2r (Evar "n" "int")])))])))]
       : list (obj_name * option FunctionBody)
       = [(Nfunction ("generic()::@0" .:: Nop OOCall)%cpp_field
             {|
               sig_params := ["$0"%cpp_type];
               sig_arity := Ar_Definite;
               sig_quals := function_qualifiers.Nc;
               sig_origin := SigTemplate (Some "int"%cpp_type) [Ktype]
             |} .<< Atype "long" >>)%cpp_name;
          (Nfunction ("generic()::@0" .:: Nop OOCall)%cpp_field
             {|
               sig_params := ["$0"%cpp_type];
               sig_arity := Ar_Definite;
               sig_quals := function_qualifiers.Nc;
               sig_origin := SigTemplate (Some "int"%cpp_type) [Ktype]
             |} .<< Atype "int" >>)%cpp_name]
       : list obj_name
