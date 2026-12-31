A "case" or "default" label can come after other labels and attributes. All the
labels of a statement mark the same point, so cpp2v prints the "case" and
"default" labels first, as items of the list of the enclosing [Sseq], where
[wp_switch] looks for them. A block around the labeled statement would end the
scope of a variable that the statement declares.

  $ check_cpp2v_templates_versions test.cpp 20
  cpp2v -v -check-types -o test_20_cpp.v --templates test_20_cpp_templates.v test.cpp -- -std=c++20 2>&1 | sed 's/^ *[0-9]* | //'
  rocq c -w -notation-overridden -w -notation-incompatible-prefix test_20_cpp_templates.v
  rocq c -w -notation-overridden -w -notation-incompatible-prefix test_20_cpp.v

The AST is the one of the same functions with these labels written first.

  $ check_cpp2v_templates_versions test_case_first.cpp 20
  cpp2v -v -check-types -o test_case_first_20_cpp.v --templates test_case_first_20_cpp_templates.v test_case_first.cpp -- -std=c++20 2>&1 | sed 's/^ *[0-9]* | //'
  rocq c -w -notation-overridden -w -notation-incompatible-prefix test_case_first_20_cpp_templates.v
  rocq c -w -notation-overridden -w -notation-incompatible-prefix test_case_first_20_cpp.v
  $ diff test_20_cpp.v test_case_first_20_cpp.v
  $ diff test_20_cpp_templates.v test_case_first_20_cpp_templates.v
