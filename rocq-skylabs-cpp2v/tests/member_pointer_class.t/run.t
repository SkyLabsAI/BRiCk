The class of a pointer to a member is the class that declares the member, also
if the program names a derived class in `&D::x`, or a typedef.

  $ setup_project
  $ cpp2v --module=unit.v --templates=templates.v test.cpp -- -target x86_64-linux-gnu -std=c++20

  $ dune build check.vo
