  $ setup_project

cpp2v should report the ABI selected by the requested clang target, not the
host platform running the test. This is observable on aarch64-linux because
both plain char and wchar_t are unsigned there, while x86_64-linux uses signed
plain char and signed wchar_t.

  $ cpp2v --module=x64.v test.cpp -- -target x86_64-linux-gnu -std=c++17
  $ cpp2v --module=aarch64.v test.cpp -- -target aarch64-linux-gnu -std=c++17
  $ dune build check.vo

BRiCk assumes the sizes of pointers to members of the Itanium C++ ABI. In the
Microsoft C++ ABI, the size depends on the inheritance of the class. So cpp2v
rejects a target with this ABI, also if wchar_t has the size that BRiCk assumes.

  $ cpp2v --module=microsoft.v test.cpp -- -target x86_64-windows-msvc -fno-short-wchar -std=c++17 2>&1 | grep -o 'cpp2v does not support.*'
  cpp2v does not support this target: BRiCk assumes the Itanium C++ ABI
  [1]

The flag -fc++-abi can select the Microsoft C++ ABI for a target that has a
different default.

  $ cpp2v --module=microsoft.v test.cpp -- -target aarch64_be-windows-msvc -fc++-abi=microsoft -fno-short-wchar -std=c++17 2>&1 | grep -o 'cpp2v does not support.*'
  cpp2v does not support this target: BRiCk assumes the Itanium C++ ABI
  [1]

The output of templates only has the same restriction, and all other
restrictions on the target.

  $ cpp2v --templates=templates.v test.cpp -- -target x86_64-windows-msvc -fno-short-wchar -std=c++17 2>&1 | grep -o 'cpp2v does not support.*'
  cpp2v does not support this target: BRiCk assumes the Itanium C++ ABI
  [1]
