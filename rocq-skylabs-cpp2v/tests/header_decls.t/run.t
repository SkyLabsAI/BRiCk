A translation unit of a header is a [sub_module] of a translation unit that
includes it, also when the header only declares a static data member or a
function with a deduced return type that the other unit defines. This needs
[--no-pruning]: src.cpp does not use all the declarations of the header.

  $ setup_project

  $ make
  $ ls *.v | wc -l | sed -e 's/ //g'
  5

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
       = ["Box<int>::ref() const"%cpp_name; "Box<int>::get() const"%cpp_name;
          "use(const Holder&)"%cpp_name; "peek(const Box<int>&)"%cpp_name;
          "npos()"%cpp_name; "later()"%cpp_name;
          "template <class> twice<int>($0) -> auto"%cpp_name]
       : list obj_name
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
       = ["Box<int>::ref() const"%cpp_name; "Box<int>::get() const"%cpp_name;
          "use(const Holder&)"%cpp_name; "peek(const Box<int>&)"%cpp_name;
          "npos()"%cpp_name; "later()"%cpp_name;
          "template <class> twice<int>($0) -> auto"%cpp_name]
       : list obj_name
