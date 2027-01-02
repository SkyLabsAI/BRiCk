// More undefined behavior with pointers to members. Each function has undefined behavior unless its comment says "unspecified". Claude (an AI) wrote this file.
extern "C" void *memcpy(void *, const void *, __SIZE_TYPE__);
struct S { int x; int y; int arr[2]; int get() { return x; } int none() { } };
struct B { int b; int f() { return 1; } virtual int v() { return 2; } virtual ~B() {} };
struct D : B { int d; int g() { return d; } virtual int w() { return 3; } };
struct D2 : B { int e; };
union U { int a; int b; float f; struct { int s; } st; };
struct A { union { int i; float f; }; int k; };
int x_ub_union_activate() { U u; u.f = 1; int U::*pm = &U::a; u.*pm = 5; return u.a; } // the member u.a does not become active: .* is not a member access expression ([class.union.general]/5)
int x_ub_union_same_type() { U u; u.a = 5; int U::*pm = &U::b; return u.*pm; }        // u.b is not active
int x_ub_anon_union() { A a; a.i = 1; float A::*pm = &A::f; return (int)(a.*pm); }    // a.f is not active
int x_ub_no_member_write() { B s; int B::*pm = static_cast<int B::*>(&D::d); s.*pm = 1; return s.b; } // the object is not a D
int x_ub_no_member_sibling() { D2 s; s.e = 1; B &r = s; int B::*pm = static_cast<int B::*>(&D::d); return r.*pm; } // the object is a D2
int x_ub_no_member_fun() { B s; int (B::*pf)() = static_cast<int (B::*)()>(&D::g); return (s.*pf)(); }
int x_ub_no_member_virtual() { B s; int (B::*pf)() = static_cast<int (B::*)()>(&D::w); return (s.*pf)(); }
int x_ub_no_member_value() { B s; int B::*pm = static_cast<int B::*>(&D::d); s.*pm; return 1; } // also when the value is not used
int x_ub_null_discard() { S s{1, 2, {}}; int S::*pm = nullptr; s.*pm; return 1; }     // null, and the value is not used
int x_ub_null_addr() { S s{1, 2, {}}; int S::*pm = nullptr; int *q = &(s.*pm); return q != nullptr; }
int x_ub_null_write() { S s{1, 2, {}}; int S::*pm = nullptr; s.*pm = 3; return s.x; }
int x_ub_null_converted() { D s; int B::*pb = nullptr; int D::*pd = pb; return s.*pd; }
int x_ub_null_object_addr() { S *q = nullptr; int S::*pm = &S::y; int *r = &(q->*pm); return r != nullptr; }
int x_ub_null_object_virtual() { B *q = nullptr; int (B::*pf)() = &B::v; return (q->*pf)(); }
int x_ub_uninit_fun() { S s{1, 2, {}}; int (S::*pf)(); return (s.*pf)(); }
int x_ub_uninit_bool() { int S::*pm; if (pm) return 1; return 0; }
int x_ub_uninit_eq() { int S::*pm; return pm == &S::x; }
int x_ub_uninit_copy() { int S::*pm; int S::*pn = pm; pn = &S::x; return pn == &S::x; }
int x_ub_const_write() { const S s{1, 2, {}}; int S::*pm = &S::x; const_cast<int &>(s.*pm) = 3; return s.x; }
int x_ub_const_member_write() { struct C { const int c; } s{1}; int C::*pm = const_cast<int C::*>(&C::c); s.*pm = 3; return s.c; }
int x_ub_volatile() { volatile S s{1, 2, {}}; int S::*pm = &S::x; return const_cast<int &>(s.*pm); }
int x_ub_array_end() { S s{1, 2, {3, 4}}; int (S::*pa)[2] = &S::arr; int i = 2; return (s.*pa)[i]; }
int x_ub_past_end_object() { S s[1] = {{1, 2, {}}}; int S::*pm = &S::x; S *q = s + 1; return q->*pm; }
int x_ub_dead_fun() { S *q = new S{1, 2, {}}; delete q; int (S::*pf)() = &S::get; return (q->*pf)(); }
int x_ub_before_ctor() { alignas(D) char buf[sizeof(D)]; D *q = reinterpret_cast<D *>(buf); int B::*pm = &B::b; return &(q->*pm) != nullptr; } // no object, and the constructor is not trivial ([class.cdtor]/1)
struct M { int m; M(int k) : m(k) {} }; struct N : M { int n() { return 4; } N() : M((this->*&N::n)()) {} };
int x_ub_fun_before_base() { N n; return n.m; }                                       // a call before the bases are initialized ([class.base.init]/16)
int x_ub_unsequenced() { S s{1, 2, {}}; int S::*pm = &S::x; return s.*pm + (s.*pm)++; }
int x_ub_unsequenced_pm() { S s{1, 2, {}}; int S::*a = &S::x; int S::*b = &S::y; int r = (s.*a = 3) + (s.*a = 4); return r + s.*b; }
int x_ub_overflow() { S s{2147483647, 2, {}}; int S::*pm = &S::x; s.*pm += 1; return s.x; }
int x_ub_no_return() { S s{1, 2, {}}; int (S::*pf)() = &S::none; return (s.*pf)(); }
int x_ub_reinterpret_fun() { S s{1, 2, {}}; auto pf = reinterpret_cast<long (S::*)(long)>(&S::get); return (int)(s.*pf)(1); } // a call through another function type
int x_ub_reinterpret_data() { S s{1, 2, {}}; auto pm = reinterpret_cast<float S::*>(&S::x); return (int)(s.*pm); } // the value is unspecified ([expr.reinterpret.cast]/10); as a float at x, aliasing
int x_ub_reinterpret_sign() { S s{1, 2, {}}; auto pm = reinterpret_cast<unsigned S::*>(&S::y); return (int)(s.*pm); } // the value of pm is unspecified ([expr.reinterpret.cast]/10); 2 in compilers
int x_ub_misaligned() { alignas(8) char buf[sizeof(S) + 1] = {}; S *q = reinterpret_cast<S *>(buf + 1); int S::*pm = &S::x; return q->*pm; }
int x_ub_bytes() { long k = 1; int S::*pm; memcpy(&pm, &k, sizeof pm); S s{1, 2, {}}; return (s.*pm) * 0; } // the bytes are not a value of the type
struct P { virtual int p() = 0; int call(int (P::*pf)()) { return (this->*pf)(); } virtual ~P() { call(&P::p); } }; struct Q : P { int p() override { return 1; } };
int x_ub_pure_dtor() { Q q; return 1; }                                               // a virtual call of a pure function during destruction
