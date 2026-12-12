A translation unit of a header is a [sub_module] of a translation unit that
includes it, also when the header only declares a static data member or a
function with a deduced return type that the other unit defines.

  $ setup_project

  $ make
  $ ls *.v | wc -l | sed -e 's/ //g'
  7

  $ dune build test.vo
       = []
       : list obj_name
       = [("View::conf"%cpp_name, Some (Ovar "Config" global_init.Extern),
           Some
             (Ovar "Config"
                (global_init.Init (Einitlist [Eint 1 "int"] None "Config"))));
          ("View::n"%cpp_name,
           Some (Ovar "const int" (global_init.Init (Eint 3 "int"))),
           Some (Ovar "const int" (global_init.Init (Eint 3 "int"))));
          ("View::si"%cpp_name,
           Some (Ovar "int" (global_init.Init (Eint 4 "int"))),
           Some (Ovar "int" (global_init.Init (Eint 4 "int"))));
          ("View::ce"%cpp_name,
           Some (Ovar "const int" (global_init.Init (Eint 5 "int"))),
           Some (Ovar "const int" (global_init.Init (Eint 5 "int"))));
          ("cx"%cpp_name, Some (Ovar "int" global_init.Extern),
           Some (Ovar "int" (global_init.Init (Eint 1 "int"))));
          ("S<int>::npos"%cpp_name,
           Some
             (Ovar "const unsigned long"
                (global_init.Init
                   (Eexplicit_cast cast_style.c "unsigned long"
                      (Ecast (Cnoop "unsigned long")
                         (Ecast (Cintegral "unsigned long")
                            (Eunop Uminus (Eint 1 "int") "int")))))),
           Some
             (Ovar "const unsigned long"
                (global_init.Init
                   (Eexplicit_cast cast_style.c "unsigned long"
                      (Ecast (Cnoop "unsigned long")
                         (Ecast (Cintegral "unsigned long")
                            (Eunop Uminus (Eint 1 "int") "int")))))));
          ("S2<int>::x"%cpp_name, Some (Ovar "int" global_init.Extern),
           Some (Ovar "int" (global_init.Init (Eint 7 "int"))));
          ("vt<int>"%cpp_name, Some (Ovar "int" global_init.ImplicitInit),
           Some
             (Ovar "int"
                (global_init.Init
                   (Eexplicit_cast cast_style.functional "int"
                      (Ecast (Cnoop "int") (Eint 1 "int"))))))]
       : list (obj_name * option ObjValue * option ObjValue)
       = ["use(const Holder&)"%cpp_name; "npos()"%cpp_name; "later()"%cpp_name;
          "twice<int>(int)"%cpp_name]
       : list obj_name
       = [("Box<int>::get() const"%cpp_name, Some ("int"%cpp_type, true),
           Some ("int"%cpp_type, true));
          ("Box<int>::ref() const"%cpp_name,
           Some ("const int&"%cpp_type, true),
           Some ("const int&"%cpp_type, true));
          ("Box<int>::get2() const"%cpp_name, Some ("int"%cpp_type, true),
           Some ("int"%cpp_type, true));
          ("Box<int>::inner() const"%cpp_name, None, None);
          ("Box<int>::outer() const"%cpp_name, None, None);
          ("peek(const Box<int>&)"%cpp_name, Some ("int"%cpp_type, true),
           Some ("int"%cpp_type, true))]
       : list (obj_name * option (type * bool) * option (type * bool))
       = []
       : list obj_name
       = [("View::conf"%cpp_name, Some (Ovar "Config" global_init.Extern),
           Some
             (Ovar "Config"
                (global_init.Init (Einitlist [Eint 1 "int"] None "Config"))));
          ("View::n"%cpp_name,
           Some (Ovar "const int" (global_init.Init (Eint 3 "int"))),
           Some (Ovar "const int" (global_init.Init (Eint 3 "int"))));
          ("View::si"%cpp_name, None, None);
          ("View::ce"%cpp_name,
           Some (Ovar "const int" (global_init.Init (Eint 5 "int"))),
           Some (Ovar "const int" (global_init.Init (Eint 5 "int"))));
          ("cx"%cpp_name, Some (Ovar "int" global_init.Extern),
           Some (Ovar "int" (global_init.Init (Eint 1 "int"))));
          ("S<int>::npos"%cpp_name,
           Some
             (Ovar "const unsigned long"
                (global_init.Init
                   (Eexplicit_cast cast_style.c "unsigned long"
                      (Ecast (Cnoop "unsigned long")
                         (Ecast (Cintegral "unsigned long")
                            (Eunop Uminus (Eint 1 "int") "int")))))),
           Some
             (Ovar "const unsigned long"
                (global_init.Init
                   (Eexplicit_cast cast_style.c "unsigned long"
                      (Ecast (Cnoop "unsigned long")
                         (Ecast (Cintegral "unsigned long")
                            (Eunop Uminus (Eint 1 "int") "int")))))));
          ("S2<int>::x"%cpp_name, Some (Ovar "int" global_init.Extern),
           Some (Ovar "int" (global_init.Init (Eint 7 "int"))));
          ("vt<int>"%cpp_name, Some (Ovar "int" global_init.ImplicitInit),
           Some
             (Ovar "int"
                (global_init.Init
                   (Eexplicit_cast cast_style.functional "int"
                      (Ecast (Cnoop "int") (Eint 1 "int"))))))]
       : list (obj_name * option ObjValue * option ObjValue)
       = ["use(const Holder&)"%cpp_name; "npos()"%cpp_name; "later()"%cpp_name;
          "twice<int>(int)"%cpp_name]
       : list obj_name
       = [("Box<int>::get() const"%cpp_name, Some ("int"%cpp_type, true),
           Some ("int"%cpp_type, true));
          ("Box<int>::ref() const"%cpp_name,
           Some ("const int&"%cpp_type, true),
           Some ("const int&"%cpp_type, true));
          ("Box<int>::get2() const"%cpp_name, Some ("int"%cpp_type, true),
           Some ("int"%cpp_type, true));
          ("Box<int>::inner() const"%cpp_name, None, None);
          ("Box<int>::outer() const"%cpp_name, None, None);
          ("peek(const Box<int>&)"%cpp_name, Some ("int"%cpp_type, true),
           Some ("int"%cpp_type, true))]
       : list (obj_name * option (type * bool) * option (type * bool))
       = []
       : list obj_name
       = ["use(const Holder&)"%cpp_name; "npos()"%cpp_name; "later()"%cpp_name;
          "twice<int>(int)"%cpp_name]
       : list obj_name
       = [("Box<int>::get() const"%cpp_name, Some ("int"%cpp_type, true),
           Some ("int"%cpp_type, true));
          ("Box<int>::ref() const"%cpp_name,
           Some ("const int&"%cpp_type, true),
           Some ("const int&"%cpp_type, true));
          ("Box<int>::get2() const"%cpp_name, Some ("int"%cpp_type, true),
           Some ("int"%cpp_type, true));
          ("Box<int>::inner() const"%cpp_name, None, None);
          ("Box<int>::outer() const"%cpp_name, None, None);
          ("peek(const Box<int>&)"%cpp_name, Some ("int"%cpp_type, true),
           Some ("int"%cpp_type, true))]
       : list (obj_name * option (type * bool) * option (type * bool))
