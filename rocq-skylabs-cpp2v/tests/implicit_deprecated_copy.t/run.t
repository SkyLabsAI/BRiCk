cpp2v declares a trivial implicit copy constructor also if it is deprecated: the
implementation can use it to pass or return the class by value
([class.temporary]/3). With elaboration, it has a body.

  $ cpp2v_command --elaborate --check-types -o elab.v test.cpp -- -std=c++20
  $ grep -o '"_ZN[^"]*C1ERKS_"' elab.v
  "_ZN7TrivialC1ERKS_"
  $ rocq c -w -notation-overridden -w -notation-incompatible-prefix elab.v

Without elaboration, it is an implicit trivial constructor.

  $ cpp2v_command --no-elaborate --check-types -o noelab.v test.cpp -- -std=c++20
  $ grep -c 'Oimplicit_copy_ctor' noelab.v
  1
  $ rocq c -w -notation-overridden -w -notation-incompatible-prefix noelab.v
