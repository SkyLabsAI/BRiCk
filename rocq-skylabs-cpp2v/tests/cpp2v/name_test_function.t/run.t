  $ name_test test.cpp
  # cpp2v --name-test=test_17_name_test.v test.cpp -- -std=c++17
  # scrub test_17_name_test.v
  Require Import skylabs.lang.cpp.mparser.
  
  #[local] Open Scope pstring_scope.
  
  Definition module_names : list Mname :=
    (
      (* Function fid() at $TESTCASE_ROOT/test.cpp:9:1 *) (Nfunction (Nglobal (Nid "fid")) function_qualifiers.N Ar_Definite nil) ::
  
      (* CXXConstructor fname::fname() at $TESTCASE_ROOT/test.cpp:11:5 *) (Nfunction (Nscoped (Nglobal (Nid "fname")) Nctor) function_qualifiers.N Ar_Definite nil) ::
  
      (* CXXDestructor fname::~fname() at $TESTCASE_ROOT/test.cpp:12:5 *) (Nscoped (Nglobal (Nid "fname")) Ndtor) ::
  
      (* CXXMethod fname::operator++() at $TESTCASE_ROOT/test.cpp:17:5 *) (Nfunction (Nscoped (Nglobal (Nid "fname")) (Nop OOPlusPlus)) function_qualifiers.N Ar_Definite nil) ::
  
      (* CXXConversion fname::operator int() at $TESTCASE_ROOT/test.cpp:18:5 *) (Nconversion (Nscoped (Nglobal (Nid "fname")) Nop_conv) function_qualifiers.N Tint) ::
  
      (* Function operator""_lit(unsigned long long) at $TESTCASE_ROOT/test.cpp:20:1 *) (Nfunction (Nglobal (Nop_lit "_lit")) function_qualifiers.N Ar_Definite (Tulonglong :: nil)) ::
  
      (* CXXDestructor extra::~extra() at $TESTCASE_ROOT/test.cpp:26:5 *) (Nscoped (Nglobal (Nid "extra")) Ndtor) ::
  
      (* CXXMethod extra::args() at $TESTCASE_ROOT/test.cpp:32:5 *) (Nfunction (Nscoped (Nglobal (Nid "extra")) (Nid "args")) function_qualifiers.N Ar_Definite nil) ::
  
      (* CXXMethod extra::args(int, bool) at $TESTCASE_ROOT/test.cpp:33:5 *) (Nfunction (Nscoped (Nglobal (Nid "extra")) (Nid "args")) function_qualifiers.N Ar_Definite (Tint :: Tbool :: nil)) ::
  
      (* CXXMethod extra::l() & at $TESTCASE_ROOT/test.cpp:34:5 *) (Nfunction (Nscoped (Nglobal (Nid "extra")) (Nid "l")) function_qualifiers.Nl Ar_Definite nil) ::
  
      (* CXXMethod extra::r() && at $TESTCASE_ROOT/test.cpp:35:5 *) (Nfunction (Nscoped (Nglobal (Nid "extra")) (Nid "r")) function_qualifiers.Nr Ar_Definite nil) ::
  
      (* CXXMethod extra::c() const at $TESTCASE_ROOT/test.cpp:36:5 *) (Nfunction (Nscoped (Nglobal (Nid "extra")) (Nid "c")) function_qualifiers.Nc Ar_Definite nil) ::
  
      (* CXXMethod extra::v() volatile at $TESTCASE_ROOT/test.cpp:37:5 *) (Nfunction (Nscoped (Nglobal (Nid "extra")) (Nid "v")) function_qualifiers.Nv Ar_Definite nil) ::
  
      (* CXXMethod extra::cvl() const volatile & at $TESTCASE_ROOT/test.cpp:38:5 *) (Nfunction (Nscoped (Nglobal (Nid "extra")) (Nid "cvl")) function_qualifiers.Ncvl Ar_Definite nil) ::
  
      (* CXXRecord fname at $TESTCASE_ROOT/test.cpp:10:1 *) (Nglobal (Nid "fname")) ::
  
      (* CXXRecord extra at $TESTCASE_ROOT/test.cpp:24:1 *) (Nglobal (Nid "extra")) ::
      nil).
  
  Definition template_names : list Mname :=
    (nil).
