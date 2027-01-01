BRiCk models [long] with the size that the target gives it. On arm32 Linux,
<<long>> has 32 bits, as do size_t and ptrdiff_t. The reproducer in
SkyLabsAI/BRiCk#595 is accepted.

  $ setup_project
  $ cpp2v --module=arm.v test.cpp -- -target arm-linux-gnueabihf -std=c++17
  $ cpp2v --module=x64.v test.cpp -- -target x86_64-linux-gnu -std=c++17
  $ show() { tr -s ' \n' ' ' < "$1" | sed -E 's/\(D/\n(D/g' | grep -o -E "$2"; }

The ABI record names the 32-bit <<long>>, and size_t, ptrdiff_t and uintptr
are <<unsigned int>> and <<int>>.

  $ grep -h -o 'abi.mkT.*' arm.v x64.v
  abi.mkT abi.Long32 int_rank.Iint int_rank.Iint int_rank.Iint Unsigned Unsigned Little lang_version.Cpp17 true true 8 true true 8 abi.Fp_contract true)
  abi.mkT abi.Long64 int_rank.Ilong int_rank.Ilong int_rank.Ilong Signed Signed Little lang_version.Cpp17 true true 16 true true 16 abi.Fp_contract true)

The fields of S are at the bit offsets 0, 32 and 64. S has size 16 and
alignment 8.

  $ show arm.v 'mkMember [^)]*\) [A-Za-z]* false None \(Build_LayoutInfo [0-9]*\)|POD [0-9]+ [0-9]+'
  mkMember (field_name.Id "a") Tlong false None (Build_LayoutInfo 0)
  mkMember (field_name.Id "b") Tlong false None (Build_LayoutInfo 32)
  mkMember (field_name.Id "c") Tlonglong false None (Build_LayoutInfo 64)
  POD 16 8
  mkMember (field_name.Id "c") Tchar false None (Build_LayoutInfo 0)
  POD 5 1

The type of sizeof and of alignof is unsigned int, and the function converts
it to unsigned long. The type of a pointer difference is int, and the function
converts it to long. On x86_64, all of them are unsigned long and long.
The name of the type of p and q (t7, for example) depends on the Clang version,
so the test prints it as tN.

  $ show arm.v 'Ecast \(Cintegral T[a-z]*\) \(E(sizeof|alignof) \(inl Tlong\) T[a-z]*\)|E(sizeof|alignof) \(inl Tlong\) T[a-z]*|Ecast \(Cintegral Tlong\) \(Ebinop Bsub .*Evar "q" t[0-9]+\)\) T[a-z]*|Ebinop Bsub .*Evar "q" t[0-9]+\)\) T[a-z]*' | sed -E 's/ t[0-9]+\)/ tN)/g'
  Ecast (Cintegral Tulong) (Esizeof (inl Tlong) Tuint)
  Ecast (Cintegral Tulong) (Ealignof (inl Tlong) Tuint)
  Ecast (Cintegral Tlong) (Ebinop Bsub (Ecast Cl2r (Evar "p" tN)) (Ecast Cl2r (Evar "q" tN)) Tint
  $ show x64.v 'Ecast \(Cintegral T[a-z]*\) \(E(sizeof|alignof) \(inl Tlong\) T[a-z]*\)|E(sizeof|alignof) \(inl Tlong\) T[a-z]*|Ecast \(Cintegral Tlong\) \(Ebinop Bsub .*Evar "q" t[0-9]+\)\) T[a-z]*|Ebinop Bsub .*Evar "q" t[0-9]+\)\) T[a-z]*' | sed -E 's/ t[0-9]+\)/ tN)/g'
  Esizeof (inl Tlong) Tulong
  Ealignof (inl Tlong) Tulong
  Ebinop Bsub (Ecast Cl2r (Evar "p" tN)) (Ecast Cl2r (Evar "q" tN)) Tlong

A long member of a packed struct is under-aligned: BRiCk models long as aligned
to its size, so cpp2v prints Trealigned 1 Tlong.

  $ show arm.v 'Field \(field_name.Id "l"\) false \(Trealigned [0-9]+ Tlong\)' | sort | uniq -c
        8 Field (field_name.Id "l") false (Trealigned 1 Tlong)
  $ show x64.v 'Field \(field_name.Id "l"\) false \(Trealigned [0-9]+ Tlong\)' | sort | uniq -c
        8 Field (field_name.Id "l") false (Trealigned 1 Tlong)

The Rocq checks use the generated ABI and layouts.

  $ dune build check.vo
