// Pointers to data members: creation, access, storage. Claude (an AI) wrote this file.
struct In { int a; int b; };
struct S { int x; int y; int arr[3]; In in; int *p; const int c; mutable int m; double d; };
static S mk() { return S{1, 2, {3, 4, 5}, {6, 7}, nullptr, 8, 9, 2.5}; }

int d_create_dot() { S s = mk(); int S::*pm = &S::y; return s.*pm; }                 // 2
int d_arrow() { S s = mk(); S *q = &s; int S::*pm = &S::x; return q->*pm; }           // 1
int d_write() { S s = mk(); int S::*pm = &S::x; s.*pm = 40; s.*pm += 2; ++(s.*pm); return s.x; } // 43
int d_arrow_write() { S s = mk(); S *q = &s; int S::*pm = &S::y; q->*pm = 7; return s.y; } // 7
int d_direct() { S s = mk(); return s.*(&S::y); }                                     // 2
int d_array_member() { S s = mk(); int (S::*pm)[3] = &S::arr; return (s.*pm)[2]; }    // 5
int d_class_member() { S s = mk(); In S::*pm = &S::in; return (s.*pm).b; }            // 7
int d_nested() { S s = mk(); In S::*pm = &S::in; int In::*pi = &In::b; return s.*pm.*pi; } // 7
int d_ptr_member() { S s = mk(); s.p = &s.y; int *S::*pm = &S::p; return *(s.*pm); }  // 2
int d_const_member() { S s = mk(); const int S::*pm = &S::c; return s.*pm; }          // 8
int d_mutable_member() { S s = mk(); int S::*pm = &S::m; s.*pm = 3; return s.m; }     // 3
int d_const_object() { const S s = mk(); int S::*pm = &S::y; return s.*pm; }          // 2
int d_const_object_mutable() { const S s = mk(); int S::*pm = &S::m; return s.*pm; }  // 9
int d_double() { S s = mk(); double S::*pm = &S::d; return (int)((s.*pm) * 2); }      // 5
int d_addr() { S s = mk(); int S::*pm = &S::y; int *q = &(s.*pm); *q = 11; return s.y; } // 11
int d_ref_bind() { S s = mk(); int S::*pm = &S::y; int &r = s.*pm; r = 12; return s.y; } // 12
int d_prvalue_object() { int S::*pm = &S::y; return mk().*pm; }                       // 2
int d_xvalue_object() { S s = mk(); int S::*pm = &S::y; int &&r = static_cast<S &&>(s).*pm; r = 5; return s.y; } // 5
int d_array_elem() { S s = mk(); int S::*pms[2] = {&S::x, &S::y}; int r = 0; for (int i = 0; i < 2; i++) r = r * 10 + s.*pms[i]; return r; } // 12
struct H { int S::*pm; int k; };
int d_in_struct() { S s = mk(); H h{&S::y, 5}; return s.*h.pm + h.k; }               // 7
int d_struct_copy() { S s = mk(); H h{&S::y, 5}; H g = h; H f{}; f = g; return s.*f.pm; } // 2
int d_param_help(S &s, int S::*pm) { return s.*pm; }
int d_param() { S s = mk(); return d_param_help(s, &S::y); }                          // 2
int S::*d_ret_help(bool b) { return b ? &S::x : &S::y; }
int d_return() { S s = mk(); return s.*d_ret_help(false); }                           // 2
int S::*g_pm = &S::y;
int S::*const g_cpm = &S::x;
constexpr int S::*g_cepm = &S::y;
int S::*g_zero;
int S::*g_arr[3] = {&S::x, &S::y};
int d_global() { S s = mk(); return s.*g_pm * 100 + s.*g_cpm * 10 + s.*g_cepm; }      // 212
int d_global_zero() { return (g_zero == nullptr) + 2 * (g_arr[2] == nullptr) + 4 * (g_arr[1] == &S::y); } // 7
int d_static_local() { static int S::*pm = &S::y; S s = mk(); return s.*pm; }         // 2
int d_assign() { S s = mk(); int S::*pm = &S::x; pm = &S::y; return s.*pm; }          // 2
int d_ref_to_pm() { S s = mk(); int S::*pm = &S::x; int S::*&r = pm; r = &S::y; return s.*pm; } // 2
int d_ptr_to_pm() { S s = mk(); int S::*pm = &S::x; int S::**r = &pm; *r = &S::y; return s.*pm; } // 2
int d_new() { S s = mk(); int S::**r = new (int S::*)(&S::y); int v = s.**r; delete r; return v; } // 2
int d_lambda() { S s = mk(); int S::*pm = &S::y; auto f = [pm](S &t) { return t.*pm; }; return f(s); } // 2
template <int S::*P> int d_tmpl_help(S &s) { return s.*P; }
int d_template() { S s = mk(); return d_tmpl_help<&S::y>(s); }                        // 2
template <class T, class C> T d_tmpl2(C &c, T C::*pm) { return c.*pm; }
int d_template2() { S s = mk(); return d_tmpl2(s, &S::y); }                           // 2
int d_qual_conv() { S s = mk(); const int S::*pm = &S::y; return s.*pm; }             // 2
int d_cond() { S s = mk(); int k = 1; return s.*(k ? &S::y : &S::x); }                // 2
int d_discard() { S s = mk(); int S::*pm = &S::y; s.*pm; pm; &S::x; return 1; }       // 1
int d_comma() { S s = mk(); int S::*pm = &S::y; return s.*(0, pm); }                  // 2
int d_sizeof() { return sizeof(int S::*) == sizeof(__PTRDIFF_TYPE__); }                // 1
int d_static_member();
struct St { static int s; int f; };
int St::s = 4;
int d_static_member() { int *p = &St::s; return *p; }                                 // 4
int d_nullptr_assign() { int S::*pm = &S::x; pm = nullptr; return pm == nullptr; }    // 1
struct Base { int b0; int b1; };
struct Der : Base { int d0; };
int d_base_name() { Der d; d.b1 = 3; int Base::*pm = &Der::b1; return d.*pm; }        // 3
int d_derived_object() { Der d; d.b1 = 4; Der *q = &d; int Base::*pm = &Base::b1; return q->*pm; } // 4
struct VDer : virtual Base { int v0; };
int d_vbase_object() { VDer d; d.b1 = 6; int Base::*pm = &Base::b1; return d.*pm; }   // 6
int d_vbase_arrow() { VDer d; d.b1 = 6; VDer *q = &d; int Base::*pm = &Base::b1; q->*pm = 8; return d.b1; } // 8
