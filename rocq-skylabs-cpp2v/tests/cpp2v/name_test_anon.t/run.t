  $ name_test test.cpp
  # cpp2v --name-test=test_17_name_test.v test.cpp -- -std=c++17
  # scrub test_17_name_test.v
  Require Import skylabs.lang.cpp.mparser.
  
  #[local] Open Scope pstring_scope.
  
  Definition module_names : list Mname :=
    (
      (* CXXRecord (anonymous namespace)::inhabit_ns at $TESTCASE_ROOT/test.cpp:9:5 *) (Nscoped (Nglobal Nanonymous) (Nid "inhabit_ns")) ::
  
      (* CXXConstructor container::container() at $TESTCASE_ROOT/test.cpp:12:5 *) (Nscoped (Nglobal (Nid "container")) (Nctor nil)) ::
  
      (* CXXDestructor container::~container() at $TESTCASE_ROOT/test.cpp:13:5 *) (Nscoped (Nglobal (Nid "container")) Ndtor) ::
  
      (* CXXRecord container at $TESTCASE_ROOT/test.cpp:11:1 *) (Nglobal (Nid "container")) ::
  
      (* CXXRecord container::(anonymous struct at $TESTCASE_ROOT/test.cpp:19:5) at $TESTCASE_ROOT/test.cpp:19:5 *) (Nscoped (Nglobal (Nid "container")) (Nrecord_by_field "inhabit_s")) ::
  
      (* CXXRecord container::(anonymous union at $TESTCASE_ROOT/test.cpp:23:5) at $TESTCASE_ROOT/test.cpp:23:5 *) (Nscoped (Nglobal (Nid "container")) (Nrecord_by_field "inhabit_u")) ::
  
      (* Enum (unnamed enum at $TESTCASE_ROOT/test.cpp:27:1) at $TESTCASE_ROOT/test.cpp:27:1 *) (Nglobal (Nenum_by_enumerator "inhabit_e")) ::
  
      (* EnumConstant inhabit_e at $TESTCASE_ROOT/test.cpp:27:8 *) (Nscoped (Nglobal (Nenum_by_enumerator "inhabit_e")) (Nid "inhabit_e")) ::
      nil).
  
  Definition template_names : list Mname :=
    (nil).
