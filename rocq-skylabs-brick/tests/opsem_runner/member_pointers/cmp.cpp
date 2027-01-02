// Comparison of pointers to members. Claude (an AI) wrote this file.
struct S { int x; int y; int f() { return 1; } int g() { return 2; } int f(int) { return 3; }
           int h() const { return 4; } int h() { return 5; }
           virtual int v() { return 6; } virtual int w() { return 7; } };
int c_eq_same() { int S::*a = &S::x, S::*b = &S::x; return (a == b) + 2 * (a != b); } // 1
int c_eq_diff() { int S::*a = &S::x, S::*b = &S::y; return (a == b) + 2 * (a != b); } // 2
int c_null_null() { int S::*a = nullptr, S::*b = nullptr; return (a == b) + 2 * (a != b); } // 1
int c_null_val() { int S::*a = nullptr, S::*b = &S::x; return (a == b) + 2 * (a != b) + 4 * (b == a); } // 2
int c_fun_same() { int (S::*a)() = &S::f, (S::*b)() = &S::f; return (a == b) + 2 * (a != b); } // 1
int c_fun_diff() { int (S::*a)() = &S::f, (S::*b)() = &S::g; return (a == b) + 2 * (a != b); } // 2
int c_fun_null() { int (S::*a)() = &S::f; return (a == nullptr) + 2 * (nullptr != a); } // 2
int c_virt_same() { int (S::*a)() = &S::v, (S::*b)() = &S::v; return (a == b) + 2 * (a != b); } // unspecified; 1
int c_virt_diff() { int (S::*a)() = &S::v, (S::*b)() = &S::w; return (a == b) + 2 * (a != b); } // unspecified; 2
int c_virt_nonvirt() { int (S::*a)() = &S::v, (S::*b)() = &S::f; return (a == b) + 2 * (a != b); } // unspecified; 2
int c_virt_null() { int (S::*a)() = &S::v; return (a == nullptr) + 2 * (a != nullptr); } // 2
union U { int a; int b; float f; int k() { return 1; } int l() { return 2; } };
int c_union() { int U::*a = &U::a, U::*b = &U::b; return (a == b) + 2 * (a != b); }   // 1
int c_union_fun() { int (U::*a)() = &U::k, (U::*b)() = &U::l; return (a == b) + 2 * (a != b); } // 2 in compilers, 1 by the text of [expr.eq]/5
struct Q { int a; const int b; };
int c_qual() { int Q::*a = &Q::a; const int Q::*b = &Q::b; return (a == b) + 2 * (a != b); } // 2
int c_qual_same() { int Q::*a = &Q::a; const int Q::*b = &Q::a; return (a == b) + 2 * (a != b); } // 1
struct E0 {};
struct NU { [[no_unique_address]] E0 a; [[no_unique_address]] E0 b; int k; };
int c_empty() { E0 NU::*a = &NU::a, NU::*b = &NU::b; return (a == b) + 2 * (a != b); } // 2
struct Z { int z[0]; int y[0]; int k; };
int c_zero_array() { int (Z::*a)[0] = &Z::z; int (Z::*b)[0] = &Z::y; return (a == b) + 2 * (a != b); } // 1, a GNU extension
struct P2 { int a; };
struct P3 : P2 { int b; };
int c_base_member() { return &P3::a == &P2::a; }                                      // 1
int c_mixed() { int P3::*a = &P3::b; int P2::*b = &P2::a; return a == b; }            // 0
int c_mixed_same() { int P3::*a = &P3::a; int P2::*b = &P2::a; return a == b; }       // 1
