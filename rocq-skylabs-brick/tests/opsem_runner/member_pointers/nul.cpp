// Null values and initialization of pointers to members. Claude (an AI) wrote this file.
struct S { int x; int y; int f() { return 1; } int g() { return 2; } };
int n_nullptr() { int S::*pm = nullptr; return pm == nullptr; }                       // 1
int n_zero() { int S::*pm = 0; return pm == nullptr; }                                // 1
int n_value() { int S::*pm{}; return pm == nullptr; }                                 // 1
int n_value2() { using T = int S::*; return T() == nullptr; }                         // 1
int n_value3() { using T = int S::*; return T{} == nullptr; }                         // 1
int n_list1() { int S::*pm{&S::x}; return pm == &S::x; }                              // 1
int n_first_not_null() { int S::*pm = &S::x; return pm != nullptr; }                  // 1
int n_default_then_assign() { int S::*pm; pm = &S::y; return pm == &S::y; }           // 1
struct A { int S::*pm; int (S::*pf)(); int k; };
int n_aggr() { A a{}; return (a.pm == nullptr) + 2 * (a.pf == nullptr); }             // 3
int n_aggr_partial() { A a{&S::x}; return (a.pm == &S::x) + 2 * (a.pf == nullptr); }  // 3
int n_value_class() { A a = A(); return (a.pm == nullptr) + 2 * (a.pf == nullptr); }  // 3
int n_array_zero() { int S::*a[3] = {}; return (a[0] == nullptr) + (a[2] == nullptr); } // 2
int n_array_partial() { int S::*a[3] = {&S::y}; return (a[0] == &S::y) + (a[2] == nullptr); } // 2
int (S::*g_farr[2])() = {&S::f};
int S::*g_zarr[4];
A g_a;
int n_global_array() { return (g_farr[0] == &S::f) + 2 * (g_farr[1] == nullptr) + 4 * (g_zarr[3] == nullptr); } // 7
int n_global_class() { return (g_a.pm == nullptr) + 2 * (g_a.pf == nullptr); }        // 3
int n_new_value() { auto *p = new A(); int r = (p->pm == nullptr) + 2 * (p->pf == nullptr); delete p; return r; } // 3
struct D { int S::*pm = nullptr; int S::*pn = &S::y; int (S::*pf)() = &S::g; };
int n_nsdmi() { D d; return (d.pm == nullptr) + 2 * (d.pn == &S::y) + 4 * (d.pf == &S::g); } // 7
struct C { int S::*pm; int (S::*pf)(); C() : pm(), pf() {} C(int) : pm(&S::y), pf(&S::g) {} };
int n_ctor_init() { C c; C e(1); return (c.pm == nullptr) + 2 * (c.pf == nullptr) + 4 * (e.pm == &S::y) + 8 * (e.pf == &S::g); } // 15
int n_fun_null() { int (S::*pf)() = nullptr; return pf == nullptr; }                  // 1
int n_bool() { int S::*pm = &S::x; int S::*pn = nullptr; return (pm ? 1 : 0) + 2 * (pn ? 1 : 0); } // 1
int n_bool_fun() { int (S::*pm)() = &S::f; int (S::*pn)() = nullptr; int r = 0; if (pm) r += 1; if (!pn) r += 2; if (pm && !pn) r += 4; return r; } // 7
int n_bool_init() { int S::*pm = &S::x; bool b(pm); bool c = static_cast<bool>(pm); return b + c; } // 2
int n_bool_while() { int S::*pm = &S::x; int n = 0; while (pm) { pm = nullptr; n++; } return n; } // 1
