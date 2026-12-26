In the body of a template, value initialization of a class that does not depend
on the template parameters is printed as the zero-initialization of the object,
as in an instance. `T()` with a template parameter `T` stays as before.
  $ check_cpp2v_templates test.cpp
  cpp2v -v -check-types -o test_17_cpp.v --templates test_17_cpp_templates.v test.cpp -- -std=c++17 2>&1 | sed 's/^ *[0-9]* | //'
  rocq c -w -notation-overridden -w -notation-incompatible-prefix test_17_cpp_templates.v
  rocq c -w -notation-overridden -w -notation-incompatible-prefix test_17_cpp.v
  $ grep -c 'Einitlist' test_17_cpp_templates.v
  9
  $ grep -o 'Econstructor.*' test_17_cpp_templates.v
  [1]
