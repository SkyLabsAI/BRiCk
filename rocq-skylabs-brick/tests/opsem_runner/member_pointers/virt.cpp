// Pointers to virtual member functions. Claude (an AI) wrote this file.
struct A { int a = 1; virtual int f() { return 10; } virtual int g() const { return 11; } virtual int p() = 0; int n() { return 12; } virtual ~A() {} };
struct B : A { int f() override { return 20; } int p() override { return 21; } int n() { return 22; } };
struct C : B { int f() override { return 30; } int g() const override { return 31; } };
struct Pad { int z = 5; virtual int q() { return 40; } virtual ~Pad() {} };
struct M : Pad, B { int f() override { return 50 + z; } };
int v_final() { C c; A &r = c; int (A::*pf)() = &A::f; return (r.*pf)(); }            // 30
int v_arrow() { B b; A *q = &b; int (A::*pf)() = &A::f; return (q->*pf)(); }          // 20
int v_inherit() { C c; A &r = c; int (A::*pf)() = &A::p; return (r.*pf)(); }          // 21
int v_const() { C c; const A &r = c; int (A::*pf)() const = &A::g; return (r.*pf)(); } // 31
int v_pure() { B b; int (A::*pf)() = &A::p; return (b.*pf)(); }                       // 21
int v_nonvirt() { B b; A &r = b; int (A::*pf)() = &A::n; return (r.*pf)(); }          // 12
int v_adjust() { M m; A &r = m; int (A::*pf)() = &A::f; return (r.*pf)(); }           // 55
int v_mid_class() { C c; B &r = c; int (B::*pf)() = &B::f; return (r.*pf)(); }        // 30
int v_qualified() { C c; A &r = c; return r.A::f() + (r.*&A::f)(); }                  // 40
int v_object() { B b; int (B::*pf)() = &B::f; return (b.*pf)(); }                     // 20
struct VB { int k = 3; virtual int f() { return k; } virtual ~VB() {} };
struct L : virtual VB { int f() override { return 100 + k; } };
struct R : virtual VB { int r = 2; };
struct J : L, R { };
struct K2 : J { int f() override { return 200 + r; } };
int v_vbase() { J j; VB &r = j; int (VB::*pf)() = &VB::f; return (r.*pf)(); }         // 103
int v_vbase2() { K2 j; R &r = j; int (VB::*pf)() = &VB::f; return (r.*pf)(); }        // 202
int v_vbase_impl() { K2 j; int (VB::*pf)() = &VB::f; return (j.*pf)(); }              // 202
struct InC { int r; virtual int f() { return 1; } InC() { int (InC::*pf)() = &InC::f; r = (this->*pf)(); } virtual ~InC() {} };
struct InD : InC { int f() override { return 2; } };
int v_in_ctor() { InD d; return d.r * 10 + (d.*&InC::f)(); }                          // 12
struct X1 { virtual X1 *self() { return this; } int i = 1; virtual ~X1() {} };
struct X2 : Pad, X1 { X2 *self() override { return this; } };
int v_covariant() { X2 x; X1 &r = x; X1 *(X1::*pf)() = &X1::self; return (r.*pf)() == &x; } // 1
struct Fin final : A { int f() override { return 60; } int p() override { return 61; } };
int v_final_class() { Fin c; int (Fin::*pf)() = &Fin::f; return (c.*pf)(); }          // 60
