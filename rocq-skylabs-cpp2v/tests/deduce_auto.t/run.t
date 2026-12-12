cpp2v deduces the return types of functions that a unit does not use. A
failed speculative instantiation does not change the translation unit: the
translation unit of the header is a [sub_module] of the unit of the source
file.

  $ setup_project

  $ make
  $ ls *.v | wc -l | sed -e 's/ //g'
  7

  $ dune build test.vo
       = []
       : list obj_name
       = []
       : list obj_name
       = ["use(const Holder&)"%cpp_name]
       : list obj_name
       = [("Box<int>::h() const"%cpp_name, Some ("int"%cpp_type, true),
           Some ("int"%cpp_type, true));
          ("Box<int>::bad() const"%cpp_name, None, None);
          ("Box<int>::good() const"%cpp_name, Some ("int"%cpp_type, true),
           Some ("int"%cpp_type, true));
          ("Box<int>::rec() const"%cpp_name, None, None)]
       : list (obj_name * option (type * bool) * option (type * bool))
       = (true, true)
       : bool * bool
       = []
       : list obj_name
       = []
       : list obj_name
       = ["use(const Holder&)"%cpp_name]
       : list obj_name
       = [("Box<int>::h() const"%cpp_name, Some ("int"%cpp_type, true),
           Some ("int"%cpp_type, true));
          ("Box<int>::bad() const"%cpp_name, None, None);
          ("Box<int>::good() const"%cpp_name, Some ("int"%cpp_type, true),
           Some ("int"%cpp_type, true));
          ("Box<int>::rec() const"%cpp_name, None, None)]
       : list (obj_name * option (type * bool) * option (type * bool))
       = (true, true)
       : bool * bool
       = ["Box2<int>::get() const"%cpp_name]
       : list obj_name
