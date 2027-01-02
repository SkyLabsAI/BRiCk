  $ name_test test.cpp
  # cpp2v --name-test=test_17_name_test.v test.cpp -- -std=c++17
  # scrub test_17_name_test.v
  Require Import skylabs.lang.cpp.mparser.
  
  #[local] Open Scope pstring_scope.
  
  Definition module_names : list Mname :=
    (
      (* CXXRecord (anonymous namespace)::inhabit_ns at $TESTCASE_ROOT/test.cpp:9:5 *) (Nscoped (Nglobal Nanonymous) (Nid "inhabit_ns")) ::
  
      (* CXXConstructor container::container() at $TESTCASE_ROOT/test.cpp:12:5 *) (Nfunction (Nscoped (Nglobal (Nid "container")) Nctor) function_qualifiers.N Ar_Definite nil) ::
  
      (* CXXDestructor container::~container() at $TESTCASE_ROOT/test.cpp:13:5 *) (Nscoped (Nglobal (Nid "container")) Ndtor) ::
  
      (* CXXRecord container at $TESTCASE_ROOT/test.cpp:11:1 *) (Nglobal (Nid "container")) ::
  
      (* CXXRecord container::(anonymous struct at $TESTCASE_ROOT/test.cpp:19:5) at $TESTCASE_ROOT/test.cpp:19:5 *) (Nscoped (Nglobal (Nid "container")) (Nfirst_child "inhabit_s")) ::
  
      (* CXXConstructor container::(anonymous struct)::(anonymous struct at $TESTCASE_ROOT/test.cpp:19:5)() at $TESTCASE_ROOT/test.cpp:19:5 *) (Nfunction (Nscoped (Nscoped (Nglobal (Nid "container")) (Nfirst_child "inhabit_s")) Nctor) function_qualifiers.N Ar_Definite nil) ::
  
      (* CXXConstructor container::(anonymous struct)::(anonymous struct at $TESTCASE_ROOT/test.cpp:19:5)(const (anonymous struct at $TESTCASE_ROOT/test.cpp:19:5) &) at $TESTCASE_ROOT/test.cpp:19:5 *) (Nfunction (Nscoped (Nscoped (Nglobal (Nid "container")) (Nfirst_child "inhabit_s")) Nctor) function_qualifiers.N Ar_Definite ((Tref (Qconst (Tnamed (Nscoped (Nglobal (Nid "container")) (Nfirst_child "inhabit_s"))))) :: nil)) ::
  
      (* CXXMethod container::(anonymous struct)::operator=(const (anonymous struct at $TESTCASE_ROOT/test.cpp:19:5) &) at $TESTCASE_ROOT/test.cpp:19:5 *) (Nfunction (Nscoped (Nscoped (Nglobal (Nid "container")) (Nfirst_child "inhabit_s")) (Nop OOEqual)) function_qualifiers.N Ar_Definite ((Tref (Qconst (Tnamed (Nscoped (Nglobal (Nid "container")) (Nfirst_child "inhabit_s"))))) :: nil)) ::
  
      (* CXXConstructor container::(anonymous struct)::(anonymous struct at $TESTCASE_ROOT/test.cpp:19:5)((anonymous struct at $TESTCASE_ROOT/test.cpp:19:5) &&) at $TESTCASE_ROOT/test.cpp:19:5 *) (Nfunction (Nscoped (Nscoped (Nglobal (Nid "container")) (Nfirst_child "inhabit_s")) Nctor) function_qualifiers.N Ar_Definite ((Trv_ref (Tnamed (Nscoped (Nglobal (Nid "container")) (Nfirst_child "inhabit_s")))) :: nil)) ::
  
      (* CXXMethod container::(anonymous struct)::operator=((anonymous struct at $TESTCASE_ROOT/test.cpp:19:5) &&) at $TESTCASE_ROOT/test.cpp:19:5 *) (Nfunction (Nscoped (Nscoped (Nglobal (Nid "container")) (Nfirst_child "inhabit_s")) (Nop OOEqual)) function_qualifiers.N Ar_Definite ((Trv_ref (Tnamed (Nscoped (Nglobal (Nid "container")) (Nfirst_child "inhabit_s")))) :: nil)) ::
  
      (* CXXDestructor container::(anonymous struct)::~(anonymous struct at $TESTCASE_ROOT/test.cpp:19:5)() at $TESTCASE_ROOT/test.cpp:19:5 *) (Nscoped (Nscoped (Nglobal (Nid "container")) (Nfirst_child "inhabit_s")) Ndtor) ::
  
      (* CXXRecord container::(anonymous union at $TESTCASE_ROOT/test.cpp:23:5) at $TESTCASE_ROOT/test.cpp:23:5 *) (Nscoped (Nglobal (Nid "container")) (Nfirst_child "inhabit_u")) ::
  
      (* CXXConstructor container::(anonymous union)::(anonymous union at $TESTCASE_ROOT/test.cpp:23:5)(const (anonymous union at $TESTCASE_ROOT/test.cpp:23:5) &) at $TESTCASE_ROOT/test.cpp:23:5 *) (Nfunction (Nscoped (Nscoped (Nglobal (Nid "container")) (Nfirst_child "inhabit_u")) Nctor) function_qualifiers.N Ar_Definite ((Tref (Qconst (Tnamed (Nscoped (Nglobal (Nid "container")) (Nfirst_child "inhabit_u"))))) :: nil)) ::
  
      (* CXXConstructor container::(anonymous union)::(anonymous union at $TESTCASE_ROOT/test.cpp:23:5)((anonymous union at $TESTCASE_ROOT/test.cpp:23:5) &&) at $TESTCASE_ROOT/test.cpp:23:5 *) (Nfunction (Nscoped (Nscoped (Nglobal (Nid "container")) (Nfirst_child "inhabit_u")) Nctor) function_qualifiers.N Ar_Definite ((Trv_ref (Tnamed (Nscoped (Nglobal (Nid "container")) (Nfirst_child "inhabit_u")))) :: nil)) ::
  
      (* CXXDestructor container::(anonymous union)::~(anonymous union at $TESTCASE_ROOT/test.cpp:23:5)() at $TESTCASE_ROOT/test.cpp:23:5 *) (Nscoped (Nscoped (Nglobal (Nid "container")) (Nfirst_child "inhabit_u")) Ndtor) ::
  
      (* Enum (unnamed enum at $TESTCASE_ROOT/test.cpp:27:1) at $TESTCASE_ROOT/test.cpp:27:1 *) (Nglobal (Nfirst_child "inhabit_e")) ::
  
      (* EnumConstant inhabit_e at $TESTCASE_ROOT/test.cpp:27:8 *) (Nscoped (Nglobal (Nfirst_child "inhabit_e")) (Nid "inhabit_e")) ::
      nil).
  
  Definition template_names : list Mname :=
    (nil).
