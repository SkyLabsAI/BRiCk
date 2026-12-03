  $ setup_project

Compiling the C++ code, use "make Q=" for debugging.
  $ make 2> /dev/null
  $ ls *.v | wc -l | sed -e 's/ //g'
  2

Compiling the generated Coq files.
  $ dune build
       = Some
           (Gstruct
              {|
                s_bases := [];
                s_fields :=
                  [{|
                     mem_name := Nid "foo";
                     mem_type := "int";
                     mem_mutable := false;
                     mem_init := None;
                     mem_layout := {| li_offset := 0 |};
                     mem_bitfield := Some 3%N
                   |};
                   {|
                     mem_name := Nid "bar";
                     mem_type := "int";
                     mem_mutable := false;
                     mem_init := None;
                     mem_layout := {| li_offset := 3 |};
                     mem_bitfield := Some 4%N
                   |}];
                s_virtuals := [];
                s_overrides := [];
                s_dtor := "C::~C()";
                s_trivially_destructible := true;
                s_delete := None;
                s_layout := POD;
                s_size := 4;
                s_alignment := 4;
                s_nonpublic_bases := []
              |})
       : option GlobDecl
       = []
       : check.M
