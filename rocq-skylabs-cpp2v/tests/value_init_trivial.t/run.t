Value initialization of an aggregate class with a trivial default constructor
is printed as the zero-initialization of the object, with the nodes of an
aggregate initialization. The constructor call stays where
that form has no rule, where the class is empty or is not an aggregate, and
where the constructor is not trivial.

  $ setup_project

Compiling the C++ code, use "make Q=" for debugging.
  $ make 2> /dev/null

Compiling the generated Coq files.
  $ dune build
       = Some (Einitlist [Eimplicit_init "int"] None "Z")
       : option Expr
       = Some
           (Einitlist
              [Einitlist [] None "Empty";
               Einitlist [Eimplicit_init "int"] None "Base";
               Eimplicit_init "int"]
              None "Der")
       : option Expr
       = Some (Einitlist_union (Nid "i") (Some (Eimplicit_init "int")) "U")
       : option Expr
       = Some
           (Einitlist
              [Eimplicit_init "bool"; Eimplicit_init "char";
               Eimplicit_init "double"; Eimplicit_init "enum E";
               Eimplicit_init "int*";
               Einitlist_union (Nid "i") (Some (Eimplicit_init "int")) "U"]
              None "Mixed")
       : option Expr
       = Some
           (Einitlist
              [Eimplicit_init "int[3]";
               Einitlist [] (Some (Eimplicit_init "int[2]")) "int[2][2]";
               Einitlist [] (Some (Eimplicit_init "enum E")) "enum E[2]";
               Einitlist [] (Some (Einitlist [Eimplicit_init "int"] None "Z"))
                 "Z[2]"]
              None "Arrays")
       : option Expr
       = Some
           (Einitlist
              [Einitlist_union (Nid "i") (Some (Eimplicit_init "int"))
                 "AnonUnion::.i";
               Eimplicit_init "int"]
              None "AnonUnion")
       : option Expr
       = Some
           (Einitlist
              [Einitlist [Eimplicit_init "int"] None "Base";
               Eimplicit_init "int"]
              None "DerConst")
       : option Expr
       = Some
           (Ecast (Cnoop "const Z") (Einitlist [Eimplicit_init "int"] None "Z"))
       : option Expr
       = Some
           (Enew
              ("operator new(unsigned long)"%cpp_name,
               "void*(unsigned long)"%cpp_type)
              [] (new_form.Allocating false) "Z" None
              (Some (Einitlist [Eimplicit_init "int"] None "Z"))
              (Some
                 {|
                   new_cleanup.fn :=
                     ("operator delete(void*, unsigned long)"%cpp_name,
                      "void(void*, unsigned long)"%cpp_type);
                   new_cleanup.pass_size := true;
                   new_cleanup.pass_align := false
                 |}))
       : option Expr
       = Some
           (Enew
              ("operator new[](unsigned long)"%cpp_name,
               "void*(unsigned long)"%cpp_type)
              [] (new_form.Allocating false) "Z"
              (Some (Ecast (Cintegral "unsigned long") (Eint 2 "int")))
              (Some
                 (Einitlist []
                    (Some (Einitlist [Eimplicit_init "int"] None "Z")) "Z[2]"))
              (Some
                 {|
                   new_cleanup.fn :=
                     ("operator delete[](void*, unsigned long)"%cpp_name,
                      "void(void*, unsigned long)"%cpp_type);
                   new_cleanup.pass_size := true;
                   new_cleanup.pass_align := false
                 |}))
       : option Expr
       = Some
           (Eandclean
              (Ecast Cl2r
                 (Emember false
                    (Ematerialize_temp
                       (Einitlist [Eimplicit_init "int"] None "Z") Xvalue)
                    (Nid "x") false "int")))
       : option Expr
       = [Einitlist [Eimplicit_init "int"] None "Z";
          Einitlist [] (Some (Einitlist [Eimplicit_init "int"] None "Z"))
            "Z[2]"]
       : list Expr
       = Some
           (Enew
              ("operator new[](unsigned long)"%cpp_name,
               "void*(unsigned long)"%cpp_type)
              [] (new_form.Allocating false) "Z"
              (Some (Ecast Cl2r (Evar "n" "unsigned long")))
              (Some
                 (Einitlist []
                    (Some (Einitlist [Eimplicit_init "int"] None "Z")) "Z[]"))
              (Some
                 {|
                   new_cleanup.fn :=
                     ("operator delete[](void*, unsigned long)"%cpp_name,
                      "void(void*, unsigned long)"%cpp_type);
                   new_cleanup.pass_size := true;
                   new_cleanup.pass_align := false
                 |}))
       : option Expr
       = Some
           (Enew
              ("operator new[](unsigned long)"%cpp_name,
               "void*(unsigned long)"%cpp_type)
              [] (new_form.Allocating false) "Z[2]"
              (Some (Ecast Cl2r (Evar "n" "unsigned long")))
              (Some
                 (Einitlist []
                    (Some
                       (Einitlist []
                          (Some (Einitlist [Eimplicit_init "int"] None "Z"))
                          "Z[2]"))
                    "Z[][2]"))
              (Some
                 {|
                   new_cleanup.fn :=
                     ("operator delete[](void*, unsigned long)"%cpp_name,
                      "void(void*, unsigned long)"%cpp_type);
                   new_cleanup.pass_size := true;
                   new_cleanup.pass_align := false
                 |}))
       : option Expr
       = [Einitlist [Eimplicit_init "int"] None "Z"]
       : list Expr
       = [Einitlist [Eimplicit_init "int"] None "Z"]
       : list Expr
       = Some (Einitlist [Eimplicit_init "int"] None "Z")
       : option Expr
       = Some (Einitlist [Eimplicit_init "enum Forward"] None "Fwd")
       : option Expr
       = Some (Einitlist [Eimplicit_init "enum Redecl"] None "HasRedecl")
       : option Expr
       = Some (Einitlist [Eimplicit_init "unsigned int"] None "HasUnderlying")
       : option Expr
       = Some
           (Einitlist [Eimplicit_init "float16"; Eimplicit_init "float128"]
              None "Floats")
       : option Expr
       = Some
           (Einitlist_union (Nfirst_child "i")
              (Some
                 (Einitlist_union (Nid "i") (Some (Eimplicit_init "int"))
                    "AnonFirst::.i"))
              "AnonFirst")
       : option Expr
       = Some
           (Einitlist_union (Nid "c") (Some (Eimplicit_init "unsigned char"))
              "PackedUnion")
       : option Expr
       = Some (Econstructor "MemPtr::MemPtr()" [] "MemPtr")
       : option Expr
       = Some (Econstructor "Bits::Bits()" [] "Bits")
       : option Expr
       = Some (Econstructor "Vol::Vol()" [] "Vol")
       : option Expr
       = Some (Econstructor "TrivialAbi::TrivialAbi()" [] "TrivialAbi")
       : option Expr
       = Some (Econstructor "Packed::Packed()" [] "Packed")
       : option Expr
       = Some (Econstructor "LongDouble::LongDouble()" [] "LongDouble")
       : option Expr
       = Some (Econstructor "Attr::Attr()" [] "Attr")
       : option Expr
       = Some (Econstructor "AttrArray::AttrArray()" [] "AttrArray")
       : option Expr
       = Some (Econstructor "HasAttrEnum::HasAttrEnum()" [] "HasAttrEnum")
       : option Expr
       = Some
           (Econstructor "HasAttrUnderlying::HasAttrUnderlying()" []
              "HasAttrUnderlying")
       : option Expr
       = Some (Econstructor "TypeOf::TypeOf()" [] "TypeOf")
       : option Expr
       = Some (Econstructor "ConstArray::ConstArray()" [] "ConstArray")
       : option Expr
       = Some (Econstructor "HasUnderEnum::HasUnderEnum()" [] "HasUnderEnum")
       : option Expr
       = Some (Econstructor "HasUnder::HasUnder()" [] "HasUnder")
       : option Expr
       = Some
           (Econstructor "HasUnderArray::HasUnderArray()" [] "HasUnderArray")
       : option Expr
       = Some (Econstructor "Placeholder::Placeholder()" [] "Placeholder")
       : option Expr
       = [Econstructor "Delegate::Delegate()" [] "Delegate"]
       : list Expr
       = Some (Econstructor "Empty::Empty()" [] "Empty")
       : option Expr
       = Some (Econstructor "Priv::Priv()" [] "Priv")
       : option Expr
       = Some (Econstructor "HasPriv::HasPriv()" [] "HasPriv")
       : option Expr
       = Some (Econstructor "Dflt::Dflt()" [] "Dflt")
       : option Expr
       = Some (Econstructor "Dflt::Dflt()" [] "Dflt")
       : option Expr
       = Some
           (Econstructor "DefaultMember::DefaultMember()" [] "DefaultMember")
       : option Expr
       = Some (Econstructor "Virtual::Virtual()" [] "Virtual")
       : option Expr
       = Some
           (Econstructor "NonTrivialMember::NonTrivialMember()" []
              "NonTrivialMember")
       : option Expr
       = Some (Econstructor "OutOfClass::OutOfClass()" [] "OutOfClass")
       : option Expr
       = Some (Econstructor "Z::Z()" [] "Z")
       : option Expr

The constructor call also stays for a member with `__unaligned`, whose type is
unsupported (the type checker rejects the assignment operator of the class):
  $ cpp2v -o unaligned.out unaligned.cpp --no-sharing -- -std=c++20 -fms-extensions 2> /dev/null
  $ grep -c 'Eimplicit_init' unaligned.out
  0
  [1]
  $ grep -c 'Econstructor (Nfunction (Nscoped (Nglobal (Nid "Unaligned")) Nctor) function_qualifiers.N Ar_Definite nil) nil' unaligned.out
  1
