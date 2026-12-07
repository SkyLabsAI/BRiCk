cpp2v prints a variable without an initializer as `global_init.NoInit` only if
the declaration is a definition: program startup zero-initializes it. A
declaration of a variable that a different unit defines is
`global_init.Extern`. The definition of a static data member out of its class
gets the initializer of the declaration in the class. A `thread_local`
variable has an `Eunsupported` initializer, also without an initializer in
the source and as a static local.
  $ CRAM_CPP2VFLAGS=--no-sharing check_cpp2v test.cpp
  cpp2v -v -check-types -o test_17_cpp.v test.cpp --no-sharing -- -std=c++17 2>&1 | sed 's/^ *[0-9]* | //'
  rocq c -w -notation-overridden -w -notation-incompatible-prefix test_17_cpp.v
  $ grep -A1 'Dvariable' test_17_cpp.v | grep -v -e '^--$' -e 'Dconstructor' -e 'Dfunction'
      (Dvariable (Nscoped (Nglobal (Nid "S")) (Nid "decl_only")) Tint global_init.Extern)
      (Dlink (Nscoped (Nglobal (Nid "S")) (Nid "decl_only")) "_ZN1S9decl_onlyE" false false None)
      (Dvariable (Nscoped (Nglobal (Nid "S")) (Nid "inl")) Tint
        (global_init.Init (Eint 3%Z Tint)))
      (Dvariable (Nscoped (Nglobal (Nid "S")) (Nid "N")) (Qconst Tint)
        (global_init.Init (Eint 5%Z Tint)))
      (Dvariable (Nglobal (Nid "zero")) Tint global_init.NoInit)
      (Dlink (Nglobal (Nid "zero")) "zero" false false None)
      (Dvariable (Nglobal (Nid "ext")) Tint global_init.Extern)
      (Dlink (Nglobal (Nid "ext")) "ext" false false None)
      (Dvariable (Nglobal (Nid "expr")) Tint
        (global_init.Init (Eint 7%Z Tint)))
      (Dvariable (Nglobal (Nid "tls")) Tint
        (global_init.Init (Eunsupported "thread_local variable" Tint)))
      (Dvariable (Nglobal (Nid "tls0")) Tint
        (global_init.Init (Eunsupported "thread_local variable" Tint)))
      (Dvariable (Nscoped (Nglobal (Nfunction function_qualifiers.N "f" nil)) (Nid "local")) Tint global_init.Delayed)
      (Dlink (Nscoped (Nglobal (Nfunction function_qualifiers.N "f" nil)) (Nid "local")) "_ZZ1fvE5local" true false None)
      (Dvariable (Nscoped (Nglobal (Nfunction function_qualifiers.N "f" nil)) (Nid "tls_local")) Tint
        (global_init.Init (Eunsupported "thread_local variable" Tint)))
