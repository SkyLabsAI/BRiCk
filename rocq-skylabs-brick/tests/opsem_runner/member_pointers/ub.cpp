// Undefined behavior. Each function has undefined behavior. Claude (an AI) wrote this file.
struct S { int x; int f() { return 1; } virtual int v() { return 2; } };
struct D : S { int d; int g() { return d; } };
int b_null_data() { S s; s.x = 1; int S::*pm = nullptr; return s.*pm; }
int b_null_fun() { S s; int (S::*pf)() = nullptr; return (s.*pf)(); }
int b_null_object() { S *q = nullptr; int S::*pm = &S::x; return q->*pm; }
int b_null_object_fun() { S *q = nullptr; int (S::*pf)() = &S::f; return (q->*pf)(); }
int b_uninit_read() { S s; int S::*pm = &S::x; return s.*pm; }
int b_uninit_pm() { S s; s.x = 1; int S::*pm; return s.*pm; }
int b_no_member() { S s; int S::*pm = static_cast<int S::*>(&D::d); return s.*pm; }
int b_dead_object() { S *q; { S s; s.x = 1; q = &s; } int S::*pm = &S::x; return q->*pm; }
union U { int a; float f; };
int b_inactive() { U u; u.a = 1; float U::*pm = &U::f; return (int)(u.*pm); }
struct P { virtual int p() = 0; int call(int (P::*pf)()) { return (this->*pf)(); } P() { call(&P::p); } };
struct PI : P { int p() override { return 1; } };
int b_pure() { PI x; return 1; }
