/*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 */

// Written by Claude. Layout probe for implicit_object_creation.md, section 3.
//
// Question: does a compiler put a later member in the tail padding of a
// struct that C can define, when that struct is a base class or a
// [[no_unique_address]] member?
//
// Build and run with a supported compiler:
//   g++ -std=c++23 implicit_object_creation_layout_probe.cpp && ./a.out
//   clang++ -std=c++23 implicit_object_creation_layout_probe.cpp && ./a.out
//
// GCC 14.2 and Clang 22.1.8 on x86-64 Linux print "not reused" for C and C2
// and "TAIL PADDING REUSED" for N and P.
#include <cstddef>
#include <cstdio>

// A struct that C can define, with 7 bytes of tail padding.
struct C { long l; char c; };
// A struct that C can define and that contains one.
struct C2 { C c; int i; };
// The same members, but not POD for the purpose of layout (Itanium ABI).
struct N { long l; char c; N() {} };
struct P { long l; private: char c; };

struct BaseC : C { char d; };
struct BaseC2 : C2 { char d; };
struct BaseN : N { char d; };
struct NuaC { [[no_unique_address]] C m; char d; };
struct NuaC2 { [[no_unique_address]] C2 m; char d; };
struct NuaN { [[no_unique_address]] N m; char d; };
struct NuaP { [[no_unique_address]] P m; char d; };
struct NuaArr { [[no_unique_address]] C m[1]; char d; };

// offsetof is conditionally-supported for these types; both compilers
// support it.
#pragma GCC diagnostic ignored "-Winvalid-offsetof"
// T: the type with the member d. B: the type of the subobject before d.
#define SHOW(T, B)                                                       \
  std::printf("%-7s sizeof=%2zu offsetof(d)=%2zu sizeof(%s)=%zu %s\n",   \
              #T, sizeof(T), offsetof(T, d), #B, sizeof(B),              \
              offsetof(T, d) < sizeof(B) ? "TAIL PADDING REUSED" : "not reused")

int main() {
  SHOW(BaseC, C);
  SHOW(BaseC2, C2);
  SHOW(BaseN, N);
  SHOW(NuaC, C);
  SHOW(NuaC2, C2);
  SHOW(NuaN, N);
  SHOW(NuaP, P);
  SHOW(NuaArr, C);
}
