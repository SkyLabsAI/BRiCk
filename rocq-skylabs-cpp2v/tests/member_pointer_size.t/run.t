BRiCk computes the size of a pointer to a member from ptrdiff_t: one word for a
data member, and two for a member function, as in the Itanium C++ ABI.

  $ setup_project
  $ cpp2v --module=x64.v test.cpp -- -target x86_64-linux-gnu -std=c++20
  $ cpp2v --module=aarch64.v test.cpp -- -target aarch64-linux-gnu -std=c++20
  $ cpp2v --module=x32.v test.cpp -- -target x86_64-linux-gnux32 -std=c++20
  $ cpp2v --module=arm.v test.cpp -- -target arm-linux-gnueabihf -std=c++20
  $ cpp2v --module=mingw.v test.cpp -- -target x86_64-w64-windows-gnu -fno-short-wchar -std=c++20

  $ cpp2v --module=unaligned.v unaligned.cpp -- -target x86_64-linux-gnu -fms-extensions -std=c++20
  $ cpp2v --module=address.v address.cpp -- -target x86_64-linux-gnu -fms-extensions -std=c++23

The Rocq checks compare the sizes with the class layouts of Clang.

  $ dune build check.vo
