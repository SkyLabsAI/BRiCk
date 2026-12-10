(*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)
Require Import skylabs.lang.cpp.parser.
Require Import skylabs.lang.cpp.parser.plugin.cpp2v.
Require Import stdpp.fin_maps.

(** * Variables whose declared alignment BRiCk cannot trust

[init_validR] gives [reference_toR] at the type that cpp2v prints for a
variable, so with its alignment. cpp2v prints these variables as
[Tunsupported], or at the lowest alignment of their declarations:
- a C-linkage variable named in the C++ mangling namespace: [_ZN1N1xE] below is
  [N::x] under its mangled name, a [char] at any address;
- a variable aligned above the page size: a loader can map its segment at the
  page alignment only;
- a variable redeclared with a lower alignment: the object has that alignment.
*)
cpp.prog tu flags "-std=c++23 --target=x86_64-linux-gnu" prog cpp:{{
  struct alignas(256) A { char c; };
  namespace N { char pad = 1; char x = 2; }
  extern "C" A _ZN1N1xE;

  typedef char C64K __attribute__((aligned(65536)));
  C64K big;

  extern long low;
  extern long low __attribute__((aligned(1)));

  long control;
}}.

Eval vm_compute in
  (tu.(symbols) !! "_ZN1N1xE"%cpp_name, tu.(symbols) !! "big"%cpp_name,
   tu.(symbols) !! "low"%cpp_name, tu.(symbols) !! "control"%cpp_name).
