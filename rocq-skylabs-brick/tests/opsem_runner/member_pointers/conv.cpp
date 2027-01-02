// Conversions of pointers to members. Claude (an AI) wrote this file.
struct B { int b0; int b1; int f() { return b1; } virtual int v() { return 1; } };
struct P { int p; };
struct D : P, B { int d; int g() { return d; } int v() override { return 2; } };
int k_b2d() { int B::*pb = &B::b1; int D::*pd = pb; D d; d.b1 = 7; return d.*pd; }    // 7
int k_b2d_init() { int D::*pd = &B::b1; D d; d.b1 = 7; return d.*pd; }                // 7
int k_b2d_named() { int D::*pd = &D::b1; D d; d.b1 = 7; return d.*pd; }               // 7
int k_b2d_fun() { int (D::*pf)() = &B::f; D d; d.b1 = 7; return (d.*pf)(); }          // 7
int k_b2d_virt() { int (D::*pf)() = &B::v; D d; return (d.*pf)(); }                   // 2
int k_b2d_null() { int B::*pb = nullptr; int D::*pd = pb; return pd == nullptr; }     // 1
int k_d2b() { int D::*pd = &D::b1; int B::*pb = static_cast<int B::*>(pd); D d; d.b1 = 7; B &r = d; return r.*pb; } // 7
int k_d2b_own() { int B::*pb = static_cast<int B::*>(&D::d); D d; d.d = 9; B &r = d; return r.*pb; } // 9
int k_d2b_fun() { int (B::*pb)() = static_cast<int (B::*)()>(&D::g); D d; d.d = 9; B &r = d; return (r.*pb)(); } // 9
int k_round() { int D::*pd = &D::d; return static_cast<int D::*>(static_cast<int B::*>(pd)) == pd; } // 1
int k_eq_mixed() { int B::*pb = &B::b1; int D::*pd = pb; return pb == pd; }           // 1
struct V { int f() { return i; } int i; };
struct V1 : V {}; struct V2 : V {}; struct VD : V1, V2 {};
int k_two_bases() { int (V1::*a)() = &V::f; int (V2::*b)() = &V::f; int (VD::*x)() = a; int (VD::*y)() = b; return (x == y) + 2 * (x != y); } // 2
int k_two_bases_data() { int V1::*a = &V::i; int V2::*b = &V::i; int VD::*x = a; int VD::*y = b; VD d; d.V1::i = 1; d.V2::i = 2; return (d.*x) * 10 + d.*y + 100 * (x == y); } // 12
int k_cstyle() { int D::*pd = &D::b1; int B::*pb = (int B::*)pd; D d; d.b1 = 3; B &r = d; return r.*pb; } // 3
int k_reinterpret() { int B::*pb = &B::b0; unsigned B::*pu = reinterpret_cast<unsigned B::*>(pb); return reinterpret_cast<int B::*>(pu) == pb; } // 1
int k_fun_reinterpret() { int (B::*pb)() = &B::f; auto pu = reinterpret_cast<void (B::*)(long)>(pb); return reinterpret_cast<int (B::*)()>(pu) == pb; } // 1
int k_const_cast() { const int B::*pc = &B::b0; int B::*pb = const_cast<int B::*>(pc); return pb == &B::b0; } // 1
int k_multi_qual() { int *D::*x = nullptr; int *const D::*y = x; return y == nullptr; } // 1
