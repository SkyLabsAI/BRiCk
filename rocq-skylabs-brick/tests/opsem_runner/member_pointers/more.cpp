// More rows for pointers to members, each accepted by Clang 22 and GCC 12 to 15 with -std=c++20. Claude (an AI) wrote this file.
#include <typeinfo>
#include <new>
extern "C" void *memcpy(void *, const void *, __SIZE_TYPE__);
static int trace;
static int mark(int k) { trace = trace * 10 + k; return k; }
struct In { int a; int b; };
struct S { int x; int y; int arr[3]; In in; int *p; int get() { return x; } int getb() { return y; } int add(int k) { return x + k; } int over(int) { return 1; } int over(long) { return 2; } };
static S mk() { return S{1, 2, {3, 4, 5}, {6, 7}, nullptr}; }
typedef int S::*PM; typedef int (S::*PF)();
struct Cnt { int v; static int copies, moves, dtors; Cnt(int k) : v(k) {} Cnt(const Cnt &o) : v(o.v) { copies++; } Cnt(Cnt &&o) : v(o.v) { moves++; } ~Cnt() { dtors++; } static void reset() { copies = moves = dtors = 0; } };
int Cnt::copies, Cnt::moves, Cnt::dtors;

// 1. The object operand of .* and ->* ([expr.mptr.oper])
struct Th { int a; int b; int data(int Th::*pm) { return this->*pm; } int cdata(int Th::*pm) const { return (*this).*pm; } void wr(int Th::*pm) { this->*pm = 8; } int lam(int Th::*pm) { return [this, pm] { return this->*pm; }(); } };
int x_this_data() { Th t{1, 2}; int r = t.data(&Th::b) * 10 + t.cdata(&Th::a); t.wr(&Th::a); return r * 10 + t.a; } // 218
int x_this_lambda() { Th t{1, 2}; return t.lam(&Th::b); }                             // 2
int x_obj_subscript() { In a[2] = {{1, 2}, {3, 4}}; int In::*pm = &In::b; return a[1].*pm; } // 4
int x_obj_array_decay() { In a[2] = {{1, 2}, {3, 4}}; int In::*pm = &In::b; return (*a).*pm * 10 + (a + 1)->*pm; } // 24
int x_obj_deref() { S s = mk(); S *q = &s; int S::*pm = &S::y; return *q.*pm + (&s)->*pm; } // 4
int x_obj_cond() { S s = mk(), t = mk(); t.y = 9; int S::*pm = &S::y; int k = 0; (k ? s : t).*pm += 1; return s.y * 100 + t.y; } // 210; GCC 12: 209, the write is lost
int x_obj_assign() { S s = mk(), t = mk(); t.y = 9; int S::*pm = &S::y; return (s = t).*pm; } // 9
int x_obj_call_ref() { static S s = mk(); auto f = []() -> S & { return s; }; int S::*pm = &S::y; f().*pm = 6; return s.y; } // 6
int x_obj_ptr_chain() { S s = mk(); struct N { N *next; S *s; } n{nullptr, &s}, m{&n, nullptr}; N *N::*pn = &N::next; S *N::*ps = &N::s; int S::*pm = &S::y; return (&m)->*pn->*ps->*pm; } // 2
struct Bs { int b0; int b1; int bget() { return b1; } }; struct Pd { int p; }; struct Dr : Pd, Bs { int d; };
int x_obj_cast() { Dr d{}; d.b1 = 5; int Bs::*pm = &Bs::b1; return (Bs &)d.*pm * 10 + static_cast<Bs *>(&d)->*pm; } // 55
int x_obj_prvalue_derived() { int Bs::*pm = &Bs::b1; int (Bs::*pf)() = &Bs::bget; return Dr{{1}, {2, 3}, 4}.*pm * 10 + (Dr{{1}, {2, 6}, 4}.*pf)(); } // 36
int x_obj_const_ptr() { const S s = mk(); const S *q = &s; int S::*pm = &S::y; const int &r = q->*pm; return r; } // 2
int x_obj_volatile() { volatile In v{1, 2}; int In::*pm = &In::b; v.*pm = 5; return v.*pm; } // 5
int x_obj_two_levels() { struct E : Dr { int e; } o{}; o.b1 = 4; int Bs::*pm = &Bs::b1; return o.*pm; } // 4
struct UPtr { S *q; S *operator->() const { return q; } S &operator*() const { return *q; } operator S *() const { return q; } };
int x_obj_user_conv() { S s = mk(); UPtr u{&s}; int S::*pm = &S::y; return u->*pm * 10 + (*u).*pm; } // 22, [over.built]: the class converts to S*
struct ToPm { operator int S::*() const { return &S::y; } };
int x_pm_user_conv() { S s = mk(); ToPm t; S *q = &s; int S::*pm = t; return q->*t * 10 + s.*pm; } // 22, [over.built]: the class converts to int S::*
int x_pm_user_conv_bool() { ToPm t; return (t ? 1 : 0) + 2 * (t == &S::y) + 4 * (t != nullptr); } // 7
struct Ov { int k; int operator->*(int j) const { return k * 10 + j; } }; struct Ov2 { In i; }; int &operator->*(Ov2 &o, int In::*pm) { return o.i.*pm; }
int x_overloaded_arrow() { Ov o{4}; Ov2 p{{1, 2}}; p->*&In::b = 7; return o->*3 + p.i.b; } // 50, operator->* is a call

// 2. The result of .* and ->*: value category, type and uses
int x_res_ops() { S s = mk(); int S::*pm = &S::x; int a = (s.*pm)++; int b = (s.*pm)--; s.*pm <<= 3; s.*pm |= 1; --(s.*pm); return a * 100 + b * 10 + s.x; } // 128
int x_res_chain_assign() { S s = mk(); int S::*a = &S::x, S::*b = &S::y; s.*a = s.*b = 5; (s.*a = 3) += 4; return s.x * 10 + s.y; } // 75
int x_res_cond_lvalue() { S s = mk(); int S::*a = &S::x, S::*b = &S::y; int k = 0; (k ? s.*a : s.*b) = 9; (0, s.*a) = 4; return s.x * 10 + s.y; } // 49
int x_res_class_assign() { S s = mk(); In S::*pi = &S::in; s.*pi = In{8, 9}; In c = s.*pi; return s.in.a * 100 + s.in.b * 10 + c.b; } // 899
int x_res_array_uses() { S s = mk(); int (S::*pa)[3] = &S::arr; int r = 0; for (int &e : s.*pa) r += e; int *q = s.*pa; return r * 100 + *(q + 1) * 10 + *(s.*pa); } // 1243
int x_res_array_xvalue() { int (S::*pa)[3] = &S::arr; return (mk().*pa)[1]; }          // 4
int x_res_array_2d() { struct A { int m[2][3]; } a{{{1, 2, 3}, {4, 5, 6}}}; int (A::*pm)[2][3] = &A::m; return (a.*pm)[1][2]; } // 6
int x_res_ptr_uses() { S s = mk(); s.p = s.arr; int *S::*pp = &S::p; ++(s.*pp); return (s.*pp)[1] * 10 + *(s.*pp - 1); } // 53
static int inc1(int k) { return k + 1; }
int x_res_fun_ptr() { struct F { int (*f)(int); } f{inc1}; int (*F::*pf)(int) = &F::f; return (f.*pf)(3) * 10 + (*(f.*pf))(4); } // 45, a plain call
int x_res_functor() { struct G { int k; int operator()(int j) const { return k + j; } }; struct F { G g; } f{{5}}; G F::*pg = &F::g; return (f.*pg)(2); } // 7, an operator call
int x_res_pm() { struct F { int F::*cur; int u; int v; } f{&F::v, 1, 2}; int F::*F::*pp = &F::cur; return f.*(f.*pp); } // 2, a member that is a pointer to a member
int x_res_pmf() { struct F { int (S::*cur)(); } f{&S::getb}; int (S::*F::*pp)() = &F::cur; S s = mk(); return (s.*(f.*pp))(); } // 2
int x_res_small_types() { enum E : short { e0, e7 = 7 }; struct F { char c; bool b; E e; unsigned char u; float f; long long l; } f{'\3', true, e7, 255, 1.5f, 1LL << 40}; char F::*pc = &F::c; bool F::*pb = &F::b; E F::*pe = &F::e; unsigned char F::*pu = &F::u; float F::*pf = &F::f; long long F::*pl = &F::l; f.*pu += 2; return f.*pc + f.*pb * 10 + f.*pe * 100 + f.*pu * 1000 + (int)(f.*pf * 2) * 10000 + (int)((f.*pl) >> 40) * 100000; } // 131713
int x_res_volatile_member() { struct F { volatile int v; } f{3}; volatile int F::*pm = &F::v; f.*pm = 6; return f.*pm; } // 6
int x_res_const_cast_mutable() { struct F { mutable int m; }; const F f{3}; int F::*pm = &F::m; const_cast<int &>(f.*pm) = 6; return f.m; } // 6, a mutable member may change ([dcl.type.cv])
int x_res_ref_casts() { S s = mk(); int S::*pm = &S::y; int &&m = static_cast<int &&>(s.*pm); m = 3; const int &c = s.*pm; const_cast<int &>(c) += 1; reinterpret_cast<unsigned &>(s.*pm) += 1u; return s.y; } // 5
template <class A, class B> constexpr bool same = false; template <class A> constexpr bool same<A, A> = true;
int x_res_decltype() { S s = mk(); const S c = mk(); int S::*pm = &S::y; (void)s; (void)c; (void)pm; return same<decltype(s.*pm), int &> + 2 * same<decltype(c.*pm), const int &> + 4 * same<decltype(mk().*pm), int &&> + 8 * same<decltype((&s)->*pm), int &>; } // 15
int x_res_unevaluated() { trace = 0; S s = mk(); int S::*pm = &S::y; int r = sizeof((mark(1), s).*pm) == sizeof(int); r += 2 * noexcept(s.*pm); r += 4 * !noexcept((s.*&S::get)()); return r * 10 + trace; } // 70
int x_res_uneval_null() { S *q = nullptr; int S::*pm = nullptr; int (S::*pf)() = nullptr; return sizeof(q->*pm) + sizeof((q->*pf)()) == 2 * sizeof(int); } // 1, null operands are permitted here
struct Nx { int f() noexcept { return 1; } };
int x_res_noexcept_call() { Nx n; int (Nx::*a)() noexcept = &Nx::f; int (Nx::*b)() = &Nx::f; (void)n; (void)a; (void)b; return noexcept((n.*a)()) + 2 * noexcept((n.*b)()); } // 1
int x_res_new_delete() { struct F { int *q; } f{nullptr}; int *F::*pm = &F::q; f.*pm = new int(6); int r = *(f.*pm); delete (f.*pm); return r; } // 6
int x_res_placement_new() { S s = mk(); int S::*pm = &S::y; new (&(s.*pm)) int(8); return s.y; } // 8
int x_res_destroy() { union F { Cnt c; F() {} ~F() {} } f; Cnt F::*pm = &F::c; new (&(f.*pm)) Cnt(4); Cnt::reset(); int r = (f.*pm).v; (f.*pm).~Cnt(); return r * 10 + Cnt::dtors; } // 41
int x_res_pseudo_dtor() { using T = int; S s = mk(); int S::*pm = &S::y; (s.*pm).~T(); new (&(s.*pm)) int(3); return s.y; } // 3
int x_res_statements() { S s = mk(); int S::*pm = &S::y; int n = 0; if (s.*pm) n += 1; while (s.*pm) { --(s.*pm); n += 10; } do { ++(s.*pm); } while (s.*pm < 3); for (; s.*pm; (s.*pm)--) n += 100; return n; } // 321
int x_res_cond_decl() { S s = mk(); int S::*pm = &S::y; if (int v = s.*pm) return v; return 0; } // 2
int x_res_index() { S s = mk(); int S::*pm = &S::y; int a[3] = {5, 6, 7}; return a[s.*pm] * 10 + (s.*pm)[a]; } // 77
int x_res_binding() { S s = mk(); In S::*pi = &S::in; auto &[a, b] = s.*pi; a = 3; auto [c, d] = s.*pi; return s.in.a * 100 + c * 10 + d; } // 337
int x_res_capture() { S s = mk(); int S::*pm = &S::y; auto f = [&r = s.*pm, v = s.*pm] { r = 8; return v; }; int k = f(); return k * 10 + s.y; } // 28
int &x_ref_help(S &s, int S::*pm) { return s.*pm; }
int x_res_return_ref() { S s = mk(); x_ref_help(s, &S::y) = 7; return s.y; }          // 7
int x_res_throw() { S s = mk(); int S::*pm = &S::y; try { throw s.*pm; } catch (int v) { return v; } return 0; } // 2
struct Pb { virtual int id() { return 1; } virtual ~Pb() {} }; struct Pc : Pb { int id() override { return 2; } }; struct Hp { Pc c; };
int x_res_polymorphic() { Hp h; Pc Hp::*pm = &Hp::c; Pb &b = h.*pm; Pb *q = &(h.*pm); return b.id() * 100 + (h.*pm).id() * 10 + (dynamic_cast<Pc *>(q) == &h.c); } // 221
int x_res_typeid_eval() { struct F { Pb *q; }; Pc c; F f{&c}; Pb *F::*pm = &F::q; return typeid(*((f.*pm))) == typeid(Pc); } // 1
int x_res_member_call() { struct F { S s; } f{mk()}; S F::*ps = &F::s; return (f.*ps).get() * 10 + (f.*ps).add(4); } // 15
int x_res_addressof() { S s = mk(); int S::*pm = &S::y; return __builtin_addressof(s.*pm) == &s.y; } // 1

// 3. Temporaries, copies and moves ([class.temporary], [class.copy.elision])
struct Hc { Cnt c; };
static Hc mkh(int k) { return Hc{Cnt(k)}; }
int x_tmp_move() { Cnt Hc::*pm = &Hc::c; Hc h = mkh(3); Cnt::reset(); Cnt a = h.*pm; Cnt b = static_cast<Hc &&>(h).*pm; Cnt c = mkh(4).*pm; return Cnt::copies * 10 + Cnt::moves + a.v * 0 + b.v * 0 + c.v * 0; } // 12, the result for an xvalue or prvalue object is an xvalue
static Cnt x_ret_help() { Hc h = mkh(3); Cnt Hc::*pm = &Hc::c; Cnt::reset(); return h.*pm; }
int x_tmp_return_copy() { Cnt c = x_ret_help(); return Cnt::copies * 10 + Cnt::moves + c.v * 0; } // 10, there is no implicit move
int x_tmp_full_expr() { Cnt Hc::*pm = &Hc::c; Cnt::reset(); int in = (mkh(3).*pm).v * 10 + Cnt::dtors; return in * 10 + Cnt::dtors; } // 301, the temporary lives until the end of the full expression
struct Tr { int v; ~Tr() { mark(v); } }; struct Ht { Tr t; int k; };
int x_tmp_extend() { trace = 0; { Tr Ht::*pm = &Ht::t; Tr &&r = Ht{{4}, 5}.*pm; mark(1); (void)r; } return trace; } // 14, .* extends the lifetime ([class.temporary]/6); GCC 12: 41
int x_tmp_extend_scalar() { trace = 0; { int Ht::*pm = &Ht::k; const int &r = Ht{{4}, 5}.*pm; mark(1); (void)r; } return trace; } // 14; GCC 12: 41
int x_tmp_extend_const() { trace = 0; { Tr &&r = Ht{{4}, 5}.*&Ht::t; mark(1); (void)r; } return trace; } // 14; GCC 12: 41
int x_tmp_param() { trace = 0; Tr Ht::*pm = &Ht::t; auto f = [](const Tr &r) { return mark(r.v + 1); }; f(Ht{{4}, 5}.*pm); return trace; } // 54
struct Hr { int a[3]; Tr t; };
int x_tmp_range_for() { trace = 0; int (Hr::*pa)[3] = &Hr::a; for (int e : Hr{{1, 2, 3}, {4}}.*pa) mark(e); return trace; } // 1234, the range declaration extends the lifetime; GCC 12: 4123, a dangling reference

// 4. Evaluation order since C++17 ([expr.mptr.oper]/4, [expr.call]/8, [expr.ass]/1)
int x_ord_pm_changed() { S s = mk(); int S::*pm = &S::x; return (pm = &S::y, s).*pm; } // 2, the object operand is first
int x_ord_pm_changed_arrow() { S s = mk(); S *q = &s; int S::*pm = &S::x; return (pm = &S::y, q)->*pm; } // 2
int x_ord_pf_changed() { S s = mk(); int (S::*pf)() = &S::get; return ((pf = &S::getb, s).*pf)(); } // 2
int x_ord_arg_changes_pf() { struct F { int f(int) { return 1; } int g(int) { return 2; } } o; int (F::*pf)(int) = &F::f; return (o.*pf)((pf = &F::g, 0)); } // 1, the function is before the arguments
int x_ord_arg_changes_obj() { S s = mk(), t = mk(); t.x = 5; S *q = &s; int (S::*pf)(int) = &S::add; return (q->*pf)((q = &t, 0)); } // 1
int x_ord_assign_changes_pm() { S s = mk(); int S::*pm = &S::x; s.*pm = (pm = &S::y, 7); return s.x * 10 + s.y; } // 17, the right operand is first
int x_ord_assign_changes_obj() { S s = mk(), t = mk(); S *q = &s; int S::*pm = &S::x; q->*pm += (q = &t, 7); return s.x * 10 + t.x; } // 18
int x_ord_postinc() { In a[2] = {{1, 2}, {3, 4}}; In *q = a; int In::*pm = &In::b; int r = q++->*pm; return r * 10 + q->*pm; } // 24
int x_ord_subscript() { In a[2] = {{1, 2}, {3, 4}}; int In::*pms[2] = {&In::a, &In::b}; int i = 0; return a[i++].*pms[i]; } // 2, i is 1 in the second operand
int x_ord_self_assign() { S s = mk(); int S::*pm = &S::y; s.*pm = (s.*pm)++ + 5; return s.y; } // 7, defined since C++17
int x_ord_call_discard() { trace = 0; S s = mk(); int S::*pm = &S::y; (void)((mark(1), s).*(mark(2), pm)); (mark(3), &s)->*(mark(4), pm); return trace; } // 1234, a discarded value is computed; GCC 12: 2134

// 5. The operand of & and the names of members ([expr.unary.op]/4, [namespace.udecl], [class.qual])
struct Am { int x; int plain() { int *q = &(Am::x); return *q; } int viaptm() { int Am::*q = &Am::x; return this->*q; } int unq() { return *&x; } };
int x_amp_paren() { Am a{4}; return a.plain() * 100 + a.viaptm() * 10 + a.unq(); }    // 444, &(C::x) is an ordinary pointer
namespace ns { struct O { struct I { int z; int g() { return z; } }; I i; }; }
int x_amp_nested_name() { ns::O o{{6}}; int ns::O::I::*pm = &ns::O::I::z; int (ns::O::I::*pf)() = &::ns::O::I::g; ns::O::I ns::O::*pi = &ns::O::i; return o.*pi.*pm * 10 + (o.*pi.*pf)(); } // 66
int x_amp_qualified_base() { Dr d{{1}, {2, 3}, 4}; int Bs::*pm = &Dr::Bs::b1; int Dr::*pd = &Dr::d; return d.*pm * 10 + d.*pd; } // 34
struct Ud : private Bs { using Bs::b1; using Bs::bget; Ud(int k) { b1 = k; } int viab() { Bs &r = *this; int Bs::*pm = &Ud::b1; return r.*pm; } };
int x_amp_using() { Ud u(5); return u.viab() * 10 + same<decltype(&Ud::b1), int Bs::*> + 2 * same<decltype(&Ud::bget), int (Bs::*)()>; } // 53, the class of the type is the base
int x_amp_alias() { using A = S; typedef const S CS; S s = mk(); int A::*a = &A::x; int CS::*b = &CS::y; int S::*c = &decltype(s)::y; return s.*a * 100 + s.*b * 10 + s.*c; } // 122
template <class T> struct Wt { T a; T get() { return a; } template <class U> U as() { return U(a) + 1; } static int run(Wt &w) { T Wt::*pm = &Wt::a; T (Wt::*pf)() = &Wt::get; return w.*pm * 10 + (w.*pf)(); } };
int x_amp_injected() { Wt<int> w{3}; long (Wt<int>::*pf)() = &Wt<int>::as<long>; return Wt<int>::run(w) * 10 + (int)(w.*pf)(); } // 334
template <class T> int dep(T &t) { return t.*&T::y + (t.*&T::getb)(); }
int x_amp_dependent() { S s = mk(); return dep(s); }                                  // 4
int x_amp_template_deduced() { struct L { static int go() { Wt<int> w{3}; int (Wt<int>::*pf)() = &Wt<int>::as; return (w.*pf)(); } }; return L::go(); } // 4, the target type gives the template argument ([over.over])
int x_amp_local_class() { struct L { int q; int f() { return q + 1; } } l{4}; int L::*pm = &L::q; int (L::*pf)() = &L::f; return l.*pm * 10 + (l.*pf)(); } // 45
int x_amp_generic_lambda() { auto l = [](auto k) { return (int)sizeof(k); }; auto pf = &decltype(l)::template operator()<char>; return (l.*pf)('a'); } // 1
int x_amp_closure() { int k = 3; auto l = [k](int j) mutable { return k += j; }; int (decltype(l)::*pf)(int) = &decltype(l)::operator(); (l.*pf)(1); return (l.*pf)(2); } // 6
struct Df { int a; Df &operator=(const Df &) = default; bool operator==(const Df &) const = default; Df(int k) : a(k) {} };
int x_amp_defaulted() { Df a(1), b(2); Df &(Df::*as)(const Df &) = &Df::operator=; bool (Df::*eq)(const Df &) const = &Df::operator==; int r = (a.*eq)(b); (a.*as)(b); return a.a * 100 + r * 10 + (a.*eq)(b); } // 201
int x_amp_implicit_assign() { In a{1, 2}, b{3, 4}; In &(In::*as)(const In &) = &In::operator=; (a.*as)(b); return a.a * 10 + a.b; } // 34, an implicitly declared function
struct Ops { int k; int operator()(int j) { return k + j; } int &operator[](int) { return k; } Ops *operator->() { return this; } bool operator!() { return k == 0; } static int st(int) { return 7; } int st(long) { return 8; } };
int x_amp_operators() { Ops o{3}; int (Ops::*c)(int) = &Ops::operator(); int &(Ops::*i)(int) = &Ops::operator[]; Ops *(Ops::*a)() = &Ops::operator->; bool (Ops::*n)() = &Ops::operator!; (o.*i)(0) = 4; return (o.*c)(1) * 100 + (o.*a)()->k * 10 + (o.*n)(); } // 540
int x_amp_static_overload() { int (*f)(int) = &Ops::st; int (Ops::*g)(long) = &Ops::st; Ops o{0}; return f(0) * 10 + (o.*g)(0); } // 78, one set gives both kinds
template <class T> struct Rq { int f() requires (sizeof(T) == 1) { return 1; } int f() requires (sizeof(T) > 1) { return 2; } };
int x_amp_requires() { Rq<int> r; int (Rq<int>::*pf)() = &Rq<int>::f; return (r.*pf)(); } // 2
int x_amp_bitfield_class() { struct F { int a : 3; int b : 5; int c; } f{1, 2, 9}; int F::*pm = &F::c; return f.*pm; } // 9, beside bit-fields

// 6. Declarators and declarations ([dcl.mptr], [dcl.fct], [dcl.spec.auto])
typedef int CF() const; typedef int NF(int);
struct Cf { int k; int f() const { return k; } int g(int j) { return k + j; } int S::*pick(bool b) { return b ? &S::x : &S::y; } int use(S &s, int S::*pm, int (S::*pf)()) { return s.*pm * 10 + (s.*pf)(); } };
int x_decl_fun_typedef() { Cf c{4}; CF Cf::*pf = &Cf::f; NF Cf::*pg = &Cf::g; return (c.*pf)() * 10 + (c.*pg)(1); } // 45, a function type with const
int x_decl_auto() { S s = mk(); auto a = &S::y; auto S::*b = &S::y; auto (S::*c)() -> int = &S::getb; decltype(&S::x) d = &S::x; const auto &e = a; return s.*a * 1000 + s.*b * 100 + (s.*c)() * 10 + s.*d + (s.*e - 2); } // 2221
int x_decl_returns_pm() { Cf c{0}; S s = mk(); int S::*(Cf::*pf)(bool) = &Cf::pick; return s.*(c.*pf)(false) * 10 + s.*(c.*pf)(true); } // 21
int (S::*x_pick_help(bool b))() { return b ? &S::get : &S::getb; }
int x_decl_fun_returns_pmf() { S s = mk(); int (S::*(*f)(bool))() = x_pick_help; return (s.*f(false))() * 10 + (s.*x_pick_help(true))(); } // 21
int x_decl_takes_pm() { Cf c{0}; S s = mk(); int (Cf::*pf)(S &, int S::*, int (S::*)()) = &Cf::use; return (c.*pf)(s, &S::y, &S::get); } // 21
template <class C, class T = int> using PmOf = T C::*;
int x_decl_alias_template() { S s = mk(); PmOf<S> a = &S::y; PmOf<S, In> b = &S::in; return s.*a * 10 + (s.*b).b; } // 27
template <class T> constexpr int T::*second = &T::y;
int x_decl_var_template() { S s = mk(); return s.*second<S>; }                        // 2
struct Sm { int a; int b; static constexpr int Sm::*pb = &Sm::b; static int (Sm::*pf)(); int f() { return a; } }; int (Sm::*Sm::pf)() = &Sm::f;
int x_decl_static_member() { Sm s{3, 4}; return s.*Sm::pb * 10 + (s.*Sm::pf)(); }     // 43
inline PM x_g_inline = &S::y; thread_local PM x_g_tls = &S::y; constinit PM x_g_ci = &S::x; static PM x_g_dyn = Cf{0}.pick(false); static thread_local PM x_g_tls0;
int x_decl_storage() { S s = mk(); return s.*x_g_inline * 1000 + s.*x_g_tls * 100 + s.*x_g_ci * 10 + s.*x_g_dyn + (x_g_tls0 != nullptr); } // 2212
int x_dflt_help(S &s, int S::*pm = &S::y, int (S::*pf)() = &S::get, int S::*pn = nullptr) { return s.*pm * 100 + (s.*pf)() * 10 + (pn == nullptr); }
int x_decl_default_arg() { S s = mk(); return x_dflt_help(s); }                       // 211
struct Later; int Later::*x_later = nullptr; int x_later_read(Later &l, int Later::*pm); struct Later { int a, b; }; int x_later_read(Later &l, int Later::*pm) { return l.*pm; }
int x_decl_incomplete() { Later l{1, 2}; return x_later_read(l, &Later::b) * 10 + (x_later == nullptr); } // 21
int x_decl_ptr_to_array() { S s = mk(); PM a[2] = {&S::x, &S::y}; PM (*pa)[2] = &a; PM (&ra)[2] = a; int r = 0; for (PM &e : a) r = r * 10 + s.*e; return r * 100 + s.*(*pa)[1] * 10 + s.*ra[0]; } // 1221
int x_decl_constants() { enum { E = (&S::x != nullptr) + 1 }; int a[(&S::x == &S::x) + 2]; switch (E) { case (&S::x != &S::y) + 1: return (int)(sizeof a / sizeof *a) * 10 + E; } return 0; } // 32
int x_decl_typedef_class() { struct Q { const int c; volatile int v; } q{1, 2}; const int Q::*const a = &Q::c; volatile int Q::*const b = &Q::v; return q.*a * 10 + q.*b; } // 12
int x_stmt_if_decl() { S s = mk(); auto f = [](int k) -> PM { return k ? &S::y : nullptr; }; int r = 0; if (PM p = f(1)) r += s.*p; if (PM p = f(0)) r += 100; else r += 10 * (p == nullptr); if (PF p = &S::get; p) r += 100 * (s.*p)(); return r; } // 112, a condition that declares a pointer to member
int x_stmt_while_decl() { S s = mk(); int n = 2, r = 0; while (PM p = n ? &S::y : nullptr) { r += s.*p; n--; } for (PM p = &S::x; p; p = nullptr) r += 10; return r; } // 14
int x_stmt_if_assign() { PM p; int r = 0; if ((p = &S::x)) r += 1; if (!(p = nullptr)) r += 2; return r; } // 3
int x_stmt_goto() { S s = mk(); int n = 0; again: PM p = n ? &S::y : &S::x; if (n++ == 0) goto again; return s.*p; } // 2

// 7. Initialization ([dcl.init])
int x_init_null_casts() { PM a = (int S::*)0, b = static_cast<PM>(nullptr), c = PM(0), d = PM(nullptr); PF e = (PF)0, f = static_cast<PF>(0), g = PF(); return (a == nullptr) + (b == nullptr) + (c == nullptr) + (d == nullptr) + (e == nullptr) + (f == nullptr) + (g == nullptr); } // 7
int x_init_empty_braces() { PM a = &S::x; a = {}; PF b = &S::get; b = {}; PM c = {}; PM d = {&S::y}; a = {&S::y}; return (a == d) + 2 * (b == nullptr) + 4 * (c == nullptr); } // 7
int x_init_nullptr_t() { decltype(nullptr) n = nullptr; PM a = &S::x; PF b = &S::get; int r = (a != n) + 2 * (b != n); a = n; b = n; return r + 4 * (a == n) + 8 * (n == b); } // 15
struct Nh { PM pm; PF pf; int k; }; struct Nn { Nh h[2]; Cnt c{1}; int z; }; struct Nb : Nh { int q; };
int x_init_value_nontrivial() { Nn n = Nn(); return (n.h[1].pm == nullptr) + 2 * (n.h[1].pf == nullptr) + 4 * (n.z == 0); } // 7
static Nn x_g_nn; static Nb x_g_nb[2];
int x_init_static_nested() { return (x_g_nn.h[1].pm == nullptr) + 2 * (x_g_nn.h[1].pf == nullptr) + 4 * (x_g_nn.z == 0); } // 7, zero-initialization is not all zero bytes
int x_init_static_base() { return (x_g_nb[1].pm == nullptr) + 2 * (x_g_nb[1].pf == nullptr); } // 3, a pointer to member in a base class; GCC 12 to 15: 2
static Nb x_g_nb1; struct Nm { Nb b; }; static Nm x_g_nm;
int x_init_static_base1() { return (x_g_nb1.pm == nullptr) + 2 * (x_g_nm.b.pm == nullptr); } // 3, without an array, and as a member; GCC 12 to 15: 0
int x_init_auto_base() { Nb a{}; Nb b = Nb(); Nb c[2] = {}; Nb *d = new Nb[2](); int r = (a.pm == nullptr) + 2 * (b.pm == nullptr) + 4 * (c[1].pm == nullptr) + 8 * (d[1].pm == nullptr); delete[] d; return r; } // 15; GCC 12 to 15: 11
int x_init_new_array() { Nh *a = new Nh[2](); PM *b = new PM[3](); PM *c = new PM[3]{&S::x}; PM *d = new PM(); int r = (a[1].pm == nullptr) + 2 * (b[2] == nullptr) + 4 * (c[2] == nullptr) + 8 * (c[0] == &S::x) + 16 * (*d == nullptr); delete[] a; delete[] b; delete[] c; delete d; return r; } // 31
int x_init_union() { union V { PM pm; PF pf; } u; u.pf = &S::get; V v{.pf = nullptr}; V x{&S::y}; return (u.pf == &S::get) + 2 * (v.pf == nullptr) + 4 * (x.pm == &S::y); } // 7
union Vu { PM pm; PF pf; }; union Vw { PM pm; int k; };
int x_init_union_braces() { Vu u{}; return u.pm == nullptr; } // 1, the first member gets {}; GCC 12 to 15: 0
int x_init_union_value() { Vu u = Vu(); Vw w = Vw(); return (u.pm == nullptr) + 2 * (w.pm == nullptr); } // 3
int x_init_union_static() { static Vu u; static Vw w; return (u.pm == nullptr) + 2 * (w.pm == nullptr); } // 3
int x_init_union_braces_small() { Vw u{}; return u.pm == nullptr; } // 1; GCC 12 to 15: 0
int x_init_designated() { Nh h{.pf = &S::getb, .k = 3}; S s = mk(); return (h.pm == nullptr) * 100 + (s.*h.pf)() * 10 + h.k; } // 123
struct Ni { PM pm; PF pf; PM arr[2]; int z = this->pm == nullptr; Ni() : pm{}, pf{}, arr{&S::x} {} };
int x_init_mem_braces() { Ni n; return (n.pm == nullptr) + 2 * (n.pf == nullptr) + 4 * (n.arr[0] == &S::x) + 8 * (n.arr[1] == nullptr) + 16 * n.z; } // 31
int x_init_ref() { PM a = &S::x; const PM &r = a; const PM &t = &S::y; PM &&u = &S::x; u = &S::y; const int S::*const &q = a; return (r == &S::x) + 2 * (t == &S::y) + 4 * (u == &S::y) + 8 * (q == &S::x); } // 15
struct Dn { PM pm; PF pf; bool operator==(const Dn &) const = default; };
int x_init_defaulted_eq() { Dn a{&S::x, &S::get}, b{&S::x, &S::getb}, c = a; return (a == b) + 2 * (a == c) + 4 * (a != b); } // 6
int x_init_placement() { alignas(PF) char buf[sizeof(PF)]; PF *q = new (buf) PF(&S::getb); S s = mk(); return (s.**q)(); } // 2

// 8. Conversions ([conv.mem], [conv.bool], [conv.qual], [conv.fctptr], [expr.static.cast], [expr.cast], [expr.reinterpret.cast])
struct Vb { int z = 3; virtual int v() { return 1; } int nx() noexcept { return z; } virtual ~Vb() {} }; struct Vp { int p = 9; virtual int q() { return 8; } virtual ~Vp() {} };
struct Vd : Vp, Vb { int d = 6; int v() override { return 20 + d; } virtual int own() { return 30 + d; } }; struct Ve : Vd { int own() override { return 40 + d; } };
int x_conv_bool_copy() { bool a = &S::x; bool b = PM(nullptr); PF pf = &S::get; bool c = pf; auto f = [](bool k) { return k; }; auto g = [](PM p) -> bool { return p != nullptr; }; return a + 2 * b + 4 * c + 8 * f(&S::y) + 16 * g(&S::x) + 32 * !pf; } // 29, also for the first member with offset 0
int x_conv_bool_ops() { PM a = &S::x, b = nullptr; PF c = &S::get; int r = (a && c) + 2 * (a || b) + 4 * (b || !c) + 8 * !!a; return r; } // 11
int x_conv_b2d_first() { int Bs::*pb = &Bs::b0; int Dr::*pd = pb; Dr d{{1}, {2, 3}, 4}; return d.*pd * 10 + (pd != nullptr); } // 21, offset 0 becomes offset 4
int x_conv_b2d_deep() { struct E : Dr { int e; } e{}; e.b1 = 6; int E::*pe = &Bs::b1; int (E::*pf)() = &Bs::bget; return e.*pe * 10 + (e.*pf)(); } // 66
int Dr::*x_g_conv = &Bs::b1; int (Dr::*const x_g_convf[2])() = {nullptr, &Bs::bget}; struct Cv { int k; int Dr::*p; int (Dr::*f)(); }; static Cv x_g_cv = {1, &Bs::b0, &Bs::bget};
int x_conv_static_init() { Dr d{{1}, {2, 3}, 4}; return d.*x_g_conv * 1000 + (d.*x_g_convf[1])() * 100 + d.*x_g_cv.p * 10 + (d.*x_g_cv.f)(); } // 3323, a conversion in a constant initializer
int x_conv_b2d_virtual() { int (Ve::*pf)() = &Vb::v; int (Ve::*po)() = &Vd::own; Ve e; Vd d; Vd &r = d; int (Vd::*pg)() = &Vb::v; return (e.*pf)() * 10000 + (e.*po)() * 100 + (r.*pg)(); } // 264626
int x_conv_b2d_noexcept() { int (Vd::*pf)() = &Vb::nx; Vd d; return (d.*pf)(); }      // 3, two conversions in one step
int x_conv_b2d_qual() { const int Dr::*pd = &Bs::b1; Dr d{{1}, {2, 3}, 4}; return d.*pd; } // 3
int x_conv_null_fun() { int (Bs::*pb)() = nullptr; int (Dr::*pd)() = pb; int (Bs::*pc)() = static_cast<int (Bs::*)()>(pd); return (pd == nullptr) + 2 * (pc == nullptr) + 4 * (pb == pd) + 8 * !pd; } // 15, the ABI value keeps a nonzero adjustment
struct Q1 : Bs {}; struct Q2 : Bs {}; struct Qd : Q1, Q2 {};
int x_conv_null_two_paths() { int (Q1::*a)() = nullptr; int (Q2::*b)() = nullptr; int (Qd::*c)() = a; int (Qd::*d)() = b; int Q1::*e = nullptr; int Q2::*f = nullptr; int Qd::*g = e; int Qd::*h = f; return (c == d) + 2 * (g == h); } // 3, null values from two bases are equal
int x_conv_d2b_null() { int Dr::*pd = nullptr; int Bs::*pb = static_cast<int Bs::*>(pd); return (pb == nullptr) + 2 * (pb == pd); } // 3
int x_conv_d2b_virtual() { int (Vb::*pb)() = static_cast<int (Vb::*)()>(&Vd::own); Ve e; Vb &r = e; return (r.*pb)(); } // 46, a virtual function that the base does not have
struct Pv : private Pd, private Bs { Pv() : Pd{1}, Bs{2, 3} {} int d = 4; int rd(int Bs::*pm) { return *this.*pm; } };
int x_conv_private_base() { int Pv::*pd = (int Pv::*)&Bs::b1; Pv v; int Bs::*pb = (int Bs::*)&Pv::d; Bs &r = (Bs &)v; return v.*pd * 10 + r.*pb; } // 34, a C cast ignores access ([expr.cast]/4)
struct Em {}; struct Ea : Em {}; struct Eb : Em {}; struct Ed : Ea, Eb { char c; };
int x_conv_d2b_minus_one() { char Ed::*pd = &Ed::c; char Eb::*pb = static_cast<char Eb::*>(pd); return (pb == nullptr) + 2 * (pb == pd); } // 2 in the standard; the ABI offset is -1, the null value; Clang and GCC: 1
int x_conv_d2b_minus_one_use() { Ed d; d.c = 5; Eb &b = d; return b.*static_cast<char Eb::*>(&Ed::c); } // 5
int x_conv_qual_levels() { struct F { int *q; } f; int k = 4; f.q = &k; int *F::*a = &F::q; const int *const F::*b = a; int *F::*c = const_cast<int *F::*>(b); return *(f.*b) * 10 + (c == a); } // 41
int x_conv_volatile() { S s = mk(); volatile int S::*a = &S::y; const volatile int S::*b = a; const int S::*c = static_cast<const int S::*>(&S::x); s.*a = 6; return s.*b * 10 + s.*c; } // 61
int x_conv_static_same() { PM a = &S::y; S s = mk(); return s.*static_cast<PM>(a) * 10 + s.*PM(a); } // 22
int x_conv_cast_overload() { S s = mk(); return (s.*static_cast<int (S::*)(long)>(&S::over))(0) * 10 + (s.*(int (S::*)(int)) & S::over)(0); } // 21, a cast selects the overload ([over.over])
int x_conv_paren_overload() { int (S::*a)(long) = (&S::over); S s = mk(); return (s.*a)(0); } // 2
int x_conv_reinterpret_null() { PM a = nullptr; long S::*b = reinterpret_cast<long S::*>(a); float In::*c = reinterpret_cast<float In::*>(a); PF d = nullptr; void (In::*e)(int) = reinterpret_cast<void (In::*)(int)>(d); return (b == nullptr) + 2 * (c == nullptr) + 4 * (e == nullptr); } // 7
int x_conv_reinterpret_class() { PM a = &S::y; S s = mk(); auto b = reinterpret_cast<double In::*>(a); auto c = reinterpret_cast<long (In::*)(long)>(&S::getb); return s.*reinterpret_cast<PM>(b) * 10 + (s.*reinterpret_cast<PF>(c))(); } // 22, a round trip through another class
int x_conv_reinterpret_same() { PM a = &S::y; S s = mk(); reinterpret_cast<PM &>(a) = &S::x; return s.*reinterpret_cast<PM>(a); } // 1
int x_conv_cond_composite() { int k = 1; Dr d{{1}, {2, 3}, 4}; int Bs::*pb = &Bs::b1; int Dr::*pd = &Dr::d; auto a = k ? pb : pd; PM b = k ? &S::x : nullptr; auto c = k ? 0 : b; PM e = &S::y; const int S::*f = &S::x; auto g = k ? e : f; return same<decltype(a), int Dr::*> * 100 + d.*a * 10 + (c == nullptr) + 2 * same<decltype(g), const int S::*> + 4 * (b == &S::x); } // 137
int x_conv_cond_noexcept() { int k = 0; int (Vb::*a)() noexcept = &Vb::nx; int (Vb::*b)() = &Vb::v; auto c = k ? a : b; Vb v; return (v.*c)() * 10 + same<decltype(c), int (Vb::*)()>; } // 11

// 9. Comparison ([expr.eq])
int x_eq_zero_literal() { PM a = &S::x; PF b = nullptr; return (a == 0) + 2 * (a != 0) + 4 * (0 == b); } // 6
int x_eq_composite_qual() { struct F { int *q; } ; int *F::*a = &F::q; const int *const F::*b = &F::q; return (a == b) + 2 * (a != b); } // 1
int x_eq_noexcept() { int (Vb::*a)() noexcept = &Vb::nx; int (Vb::*b)() = &Vb::nx; return (a == b) + 2 * (a != b); } // 1
int x_eq_fun_bases() { int (Bs::*a)() = &Bs::bget; int (Dr::*b)() = a; int (Dr::*c)() = &Dr::bget; return (a == b) + 2 * (b == c); } // 3
struct Un { union { int a; unsigned b; int c; struct { int d; int e; }; }; int f; };
int x_eq_union_runtime() { int Un::*volatile a = &Un::a; int Un::*volatile b = &Un::c; return (a == b) + 2 * (a != b); } // 1
int x_eq_union_constexpr() { union V { int a; int b; }; constexpr bool r = &V::a == &V::b; return r; } // 1 in [expr.eq]/4.5; Clang 22: 0, GCC: 1
int x_eq_union_vs_struct() { int Un::*volatile a = &Un::a; int Un::*volatile d = &Un::d; return (a == d) + 2 * (a != d); } // 1 in compilers, 2 by the text of [expr.eq]/4: d is a member of a struct in the union

// 10. Templates and overload resolution ([temp.arg.nontype], [temp.deduct.type], [over.ics.rank])
template <auto P> struct Au { static int rd(S &s) { return s.*P; } static int n; }; template <auto P> int Au<P>::n = 0;
int x_tmpl_auto() { S s = mk(); Au<&S::x>::n = 3; Au<&S::y>::n = 4; return Au<&S::y>::rd(s) * 100 + Au<&S::x>::n * 10 + Au<&S::y>::n; } // 234
template <int S::*P> int x_null_help() { if constexpr (P == nullptr) return 1; else return 2; }
int x_tmpl_null() { return x_null_help<nullptr>() * 100 + x_null_help<&S::x>() * 10 + x_null_help<PM{}>(); } // 121
template <int S::*...Ps> int x_pack_help(S &s) { return (0 + ... + (s.*Ps)); } template <class... T> int x_pack2_help(S &s, T S::*...ps) { return ((s.*ps) + ...); }
int x_tmpl_pack() { S s = mk(); return x_pack_help<&S::x, &S::y>(s) * 10 + x_pack2_help(s, &S::y, &S::y); } // 34
template <int S::*P = &S::y> int x_dflt_tmpl(S &s) { return (&s)->*P; }
int x_tmpl_default() { S s = mk(); return x_dflt_tmpl(s); }                           // 2
template <int (Vb::*F)()> int x_nttp_fun(Vb &b) { return (b.*F)(); }
int x_tmpl_nttp_fun() { Vd d; return x_nttp_fun<&Vb::v>(d) * 10 + x_nttp_fun<&Vb::nx>(d); } // 263, a virtual function, and [conv.fctptr] in a template argument
template <int (S::*F)(long)> int x_nttp_over(S &s) { return (s.*F)(0); }
int x_tmpl_nttp_overload() { S s = mk(); return x_nttp_over<&S::over>(s); } // 2
struct Kp { int S::*p; int k; }; template <Kp K> int x_nttp_class(S &s) { return s.*K.p * 10 + K.k; }
int x_tmpl_class_nttp() { S s = mk(); return x_nttp_class<Kp{&S::y, 5}>(s); }         // 25
template <class T> struct Tm { static constexpr int k = 0; }; template <class T, class C> struct Tm<T C::*> { static constexpr int k = 1; }; template <class R, class C, class... A> struct Tm<R (C::*)(A...)> { static constexpr int k = 2 + sizeof...(A); }; template <class R, class C, bool N> struct Tm<R (C::*)() const noexcept(N)> { static constexpr int k = 8 + N; };
struct Tf { int a; int f(int, int) { return 0; } int g() const noexcept { return 0; } int h() const { return 0; } };
int x_tmpl_partial() { return Tm<int>::k * 10000 + Tm<decltype(&Tf::a)>::k * 1000 + Tm<decltype(&Tf::f)>::k * 100 + Tm<decltype(&Tf::g)>::k * 10 + Tm<decltype(&Tf::h)>::k; } // 1498
template <class T, class C> struct Gu { T C::*p; Gu(T C::*q) : p(q) {} };
int x_tmpl_ctad() { S s = mk(); Gu g(&S::y); return s.*g.p; }                         // 2
template <class M, class C> int x_inv(M C::*pm, C &c) { if constexpr (requires { (c.*pm)(); }) return (c.*pm)(); else return c.*pm + 10; }
int x_tmpl_any_member() { S s = mk(); return x_inv(&S::get, s) * 100 + x_inv(&S::y, s); } // 112, M is an int or a function type
int x_ov(bool) { return 1; } int x_ov(int S::*) { return 2; } int x_ov2(bool) { return 1; } int x_ov2(int Dr::*) { return 2; } int x_ov3(...) { return 1; } int x_ov3(bool) { return 2; }
struct Rb : Dr {}; int x_ov4(int Dr::*) { return 1; } int x_ov4(int Rb::*) { return 2; }
int x_ov_rank() { return x_ov(nullptr) * 10000 + x_ov(&S::x) * 1000 + x_ov2(&Bs::b0) * 100 + x_ov3(&S::x) * 10 + x_ov4(&Bs::b0); } // 22221
int x_ov_arg_help(int (S::*pf)(long)) { S s = mk(); return (s.*pf)(0); }
int x_ov_arg() { int (S::*pf)(int); pf = &S::over; S s = mk(); return x_ov_arg_help(&S::over) * 10 + (s.*pf)(0); } // 21, the parameter and the assignment select the overload
namespace adl { struct K { int a; }; int look(int K::*) { return 5; } }
int x_ov_adl() { return look(&adl::K::a); }                                           // 5, lookup in the namespace of the class

// 11. Calls ([expr.call])
struct Rt { int k; Rt &self() { return *this; } Rt val() const { return Rt{k + 1}; } Rt *ptr() { return this; } int get() const { return k; } int cr() const & { return k; } int crr() const && { return k + 1; } int cv() const volatile { return 5; } int inl(In i) { return i.a * 10 + i.b; } int conv(long l, double d) { return (int)(l + d * 2); } const int (&arr())[2] { static const int a[2] = {3, 4}; return a; } Cnt cnt(Cnt c) { return Cnt(c.v + k); } void nop() {} };
int x_call_chain() { Rt r{3}; Rt &(Rt::*a)() = &Rt::self; Rt (Rt::*b)() const = &Rt::val; Rt *(Rt::*c)() = &Rt::ptr; int (Rt::*g)() const = &Rt::get; int Rt::*pm = &Rt::k; return (((r.*a)().*b)().*g)() * 100 + ((r.*c)()->*g)() * 10 + (r.*b)().*pm; } // 434
int x_call_const_ref_rvalue() { int (Rt::*a)() const & = &Rt::cr; int (Rt::*b)() const && = &Rt::crr; return (Rt{3}.*a)() * 10 + (Rt{3}.*b)(); } // 34, C++20 permits `const &` for an rvalue
int x_call_cv() { const volatile Rt r{3}; Rt s{1}; int (Rt::*a)() const volatile = &Rt::cv; return (r.*a)() * 10 + (s.*a)(); } // 55
int x_call_arg_conv() { Rt r{3}; int (Rt::*a)(In) = &Rt::inl; int (Rt::*b)(long, double) = &Rt::conv; return (r.*a)({4, 5}) * 10 + (r.*b)('\1', 2); } // 455
int x_call_array_ref() { Rt r{3}; const int (&(Rt::*a)())[2] = &Rt::arr; return (r.*a)()[1]; } // 4
int x_call_class_arg() { Rt r{3}; Cnt (Rt::*a)(Cnt) = &Rt::cnt; Cnt c(1); Cnt::reset(); int v = (r.*a)(c).v; return v * 1000 + Cnt::copies * 100 + Cnt::moves * 10 + Cnt::dtors; } // 4102
int x_call_void() { Rt r{3}; void (Rt::*a)() = &Rt::nop; (r.*a)(); return ((r.*a)(), 4); } // 4
int x_call_parens() { S s = mk(); PF pf = &S::getb; return ((s.*pf))() * 10 + (((s).*(pf)))(); } // 22
int x_call_cond_pf() { S s = mk(); int k = 0; return (s.*(k ? &S::get : &S::getb))() * 10 + (s.*(0, &S::get))(); } // 21
struct Cb { S *obj; PF pf; PF tab[2]; int fire() { return (obj->*pf)() * 10 + (obj->*tab[1])(); } };
int x_call_stored() { S s = mk(); Cb c{&s, &S::getb, {&S::getb, &S::get}}; PF *pp = c.tab; return c.fire() * 100 + (c.obj->*c.pf)() * 10 + (s.**pp)(); } // 2122
int x_call_throw() { struct F { int f(int k) { if (k) throw k; return 0; } } o; int (F::*pf)(int) = &F::f; try { (o.*pf)(6); } catch (int k) { return k; } return 0; } // 6
static int va2(int n, ...) { __builtin_va_list ap; __builtin_va_start(ap, n); PF pf = __builtin_va_arg(ap, PF); int k = __builtin_va_arg(ap, int); __builtin_va_end(ap); S s = mk(); return (s.*pf)() * 10 + k; }
int x_call_varargs_pf() { return va2(2, &S::getb, 7); }                               // 27

// 12. Virtual functions and construction ([class.virtual], [class.cdtor])
struct Ca { int r = 0; int *out; Ca(int *o) : out(o) {} virtual int f() { return 1; } int go(int (Ca::*pf)()) { return (this->*pf)(); } virtual ~Ca() { *out = *out * 10 + go(&Ca::f); } };
struct Cb2 : Ca { int s; Cb2(int *o) : Ca(o), s((this->*&Ca::f)()) {} int f() override { return 2; } ~Cb2() { *out = go(&Ca::f); } };
struct Cc : Cb2 { using Cb2::Cb2; int f() override { return 3; } };
int x_virt_dtor() { int k = 0, s; { Cc c(&k); s = c.s; } return s * 100 + k; }        // 221, the class whose constructor or destructor runs gives the function
struct Vk { virtual int f() & { return 1; } virtual int g(int n, ...) { return n; } virtual Cnt h(Cnt c) { return Cnt(c.v); } virtual int pd() = 0; virtual ~Vk() {} }; int Vk::pd() { return 7; }
struct Vl : Vk { int f() & override { return 2; } int g(int n, ...) override { return n + 1; } Cnt h(Cnt c) override { return Cnt(c.v + 1); } int e = 4; private: int pd() override { return Vk::pd() + e; } };
int x_virt_kinds() { Vl l; Vk &k = l; int (Vk::*f)() & = &Vk::f; int (Vk::*g)(int, ...) = &Vk::g; Cnt (Vk::*h)(Cnt) = &Vk::h; int (Vk::*p)() = &Vk::pd; return (k.*f)() * 1000 + (k.*g)(3, 5) * 100 + (k.*h)(Cnt(1)).v * 10 + (k.*p)() - 11; } // 2420, a private overrider of a pure function with a body
int x_virt_second_base() { Ve e; Vb *q = &e; int (Vb::*pf)() = &Vb::v; int (Vp::*pg)() = &Vp::q; return (q->*pf)() * 10 + (e.*pg)(); } // 268
struct Mid1 : Vb { }; struct Mid2 : virtual Mid1 { int m = 1; int v() override { return 50 + z; } };
int x_virt_conv_in_vbase() { int (Mid1::*pf)() = &Vb::v; Mid2 o; Mid1 *q = &o; return (o.*pf)() + (q->*pf)(); } // 106
struct Cw { int a, b; Cw(int Cw::*pm) : a(1), b(2) { this->*pm = 7; } int sum() const { return a * 10 + b; } }; struct Cx : Cw { int c = 3; int r; Cx() : Cw(&Cw::b), r((this->*&Cw::sum)() + this->*&Cx::c) {} };
int x_virt_ctor_access() { Cx c; return c.r; } // 20, access to members during construction

// 13. Exceptions and typeid ([except.handle]/3, [expr.typeid])
int x_exc_ref() { try { throw &S::y; } catch (int S::*&pm) { S s = mk(); return s.*pm; } return 0; } // 2
int x_exc_const_ref() { try { throw &S::y; } catch (int S::*const &pm) { S s = mk(); return s.*pm; } return 0; } // 2
int x_exc_no_b2d() { try { throw &Bs::b1; } catch (int Dr::*) { return 1; } catch (int Bs::*) { return 2; } return 0; } // 2, a handler does not apply [conv.mem]
int x_exc_noexcept() { try { throw &Vb::nx; } catch (int (Vb::*pf)()) { Vb v; return (v.*pf)(); } catch (...) { return 5; } return 0; } // 3, a handler applies [conv.fctptr]
int x_exc_noexcept_no() { try { int (Vb::*p)() = &Vb::nx; throw p; } catch (int (Vb::*)() noexcept) { return 1; } catch (int (Vb::*)()) { return 2; } return 0; } // 2; GCC 12 to 15: 1
int x_exc_nullptr_fun() { try { throw nullptr; } catch (int (S::*pf)()) { return pf == nullptr; } return 0; } // 1
int x_exc_not_ptr() { try { throw &S::y; } catch (int *) { return 1; } catch (int) { return 2; } catch (bool) { return 3; } catch (int In::*) { return 4; } catch (...) { return 5; } return 0; } // 5
int x_typeid_types() { return (typeid(int S::*) == typeid(const int S::*)) + 2 * (typeid(&Dr::b1) == typeid(int Bs::*)) + 4 * (typeid(&S::get) == typeid(int (S::*)())) + 8 * (typeid(int (Vb::*)()) == typeid(int (Vb::*)() noexcept)); } // 6

// 14. Members of special classes
struct [[gnu::packed]] Pk { char c; int x; short s; };
int x_mem_packed() { Pk p{1, 7, 3}; int Pk::*pm = &Pk::x; short Pk::*ps = &Pk::s; p.*pm += 1; Pk *q = &p; return q->*pm * 10 + p.*ps; } // 83, GNU, the member is not aligned
struct Ag { char c; alignas(16) int x; [[gnu::aligned(8)]] short s; };
int x_mem_aligned() { Ag a{1, 7, 3}; int Ag::*pm = &Ag::x; short Ag::*ps = &Ag::s; return a.*pm * 10 + a.*ps; } // 73
struct Nu { [[no_unique_address]] Em e; [[no_unique_address]] In i; int k; };
int x_mem_nua() { Nu n{{}, {1, 2}, 3}; In Nu::*pi = &Nu::i; int Nu::*pk = &Nu::k; Em Nu::*pe = &Nu::e; Em c = n.*pe; (void)c; return (n.*pi).b * 10 + n.*pk; } // 23
struct Gz { int n; int z[0]; int y; };
int x_mem_zero_array() { Gz g{1, {}, 5}; int (Gz::*pm)[0] = &Gz::z; return *(int (*)[0])&(g.*pm) == &g.y ? 1 : 0; } // 1, GNU, the array is at the address of y
struct Cs1 { int a; int b; }; struct Cs2 { int a; float f; }; union Cu { Cs1 one; Cs2 two; };
int x_mem_common_seq() { Cu u{.one = {4, 5}}; Cs2 Cu::*pm = &Cu::two; return (u.*pm).a; } // 4, the common initial sequence ([class.mem.general])
int x_mem_union_class() { Cu u{.one = {4, 5}}; Cs1 Cu::*p1 = &Cu::one; int Cs1::*pb = &Cs1::b; u.*p1.*pb = 6; return u.one.b; } // 6
int x_mem_anon_nested() { Un u; u.e = 8; u.f = 2; int Un::*pm = &Un::e; int Un::*pf = &Un::f; return u.*pm * 10 + u.*pf; } // 82, a struct in a union, both anonymous
struct An { int h; struct { int i; union { int j; float f; }; }; }; struct Ad : Pd, An { };
int x_mem_anon_conv() { Ad a; a.j = 6; int Ad::*pm = &An::j; float An::*pf = &Ad::f; return a.*pm * 10 + (pf != nullptr); } // 61
template <int An::*P> int x_anon_tmpl(An &a) { return a.*P; }
int x_mem_anon_tmpl() { An a; a.i = 3; a.j = 4; return x_anon_tmpl<&An::i>(a) * 10 + x_anon_tmpl<&An::j>(a); } // 34
int x_mem_enclosing_lambda() { auto l = [] { return &An::i; }; An a; a.i = 3; return a.*l(); } // 3

// 15. Constant expressions ([expr.const])
struct Kb { int b; constexpr virtual int v() const { return 1; } constexpr int g() const { return b; } }; struct Kd : Pd, Kb { int d; constexpr Kd(int k) : Pd{1}, Kb(), d(k) { b = k + 1; } constexpr int v() const override { return d; } };
constexpr int x_ce_help(int k) { Kd d(k); int Kb::*pb = &Kb::b; int Kd::*pd = pb; d.*pd += 1; int (Kd::*pf)() const = &Kb::g; return (d.*pf)() * 10 + (static_cast<const Kb &>(d).*&Kb::v)(); }
int x_const_all() { constexpr int r = x_ce_help(4); static_assert(r == 64); return r + x_ce_help(5) - 75; } // 64
int x_const_d2b() { constexpr int Kd::*pd = &Kd::d; constexpr int Kb::*pb = static_cast<int Kb::*>(pd); static_assert(static_cast<int Kd::*>(pb) == pd); Kd d(7); return static_cast<const Kb &>(d).*pb; } // 7
int x_const_static_assert() { static_assert(&S::x); constexpr PM t[2] = {&S::x}; static_assert(!t[1] && t[0]); constexpr bool b = PM(nullptr); return b; } // 0

// 16. GNU extensions and the ABI
int x_gnu_elvis() { PM n = nullptr, a = &S::y; S s = mk(); return s.*(n ?: &S::x) * 100 + s.*(a ?: &S::x) * 10 + (s.*a ?: 9); } // 122
int x_gnu_typeof() { __typeof__(&S::x) a = &S::y; S s = mk(); __typeof__(s.*a) &r = s.*a; r = 6; return s.y; } // 6
int x_gnu_stmt_expr_obj() { S s = mk(); S *q = &s; PF pf = &S::getb; return ({ q; })->*&S::y * 10 + (({ q; })->*({ pf; }))(); } // 22
int x_gnu_compound_literal() { S s = mk(); return s.*((Kp){&S::y, 5}).p; }            // 2
int x_gnu_case_range() { S s = mk(); PM a = &S::y; switch (s.*a) { case 1 ... 3: return 4; } return 0; } // 4
typedef int V4 __attribute__((vector_size(16)));
int x_gnu_vector() { struct F { V4 v; _Complex double c; __int128 i; } f{{1, 2, 3, 4}, 0, 5}; V4 F::*pv = &F::v; __int128 F::*pi = &F::i; _Complex double F::*pc = &F::c; (f.*pv)[1] = 6; __real__(f.*pc) = 2; return (f.*pv)[1] * 100 + (int)(f.*pi) * 10 + (int)__real__(f.*pc); } // 652
int x_gnu_asm() { S s = mk(); PM a = &S::y; asm("" : "+r"(s.*a)); asm("" : "+m"(s.*a)); return s.y; } // 2
int x_gnu_ms_abi() { struct F { int k; __attribute__((ms_abi)) int f(int a, int b) { return k * 100 + a * 10 + b; } } f{1}; __attribute__((ms_abi)) int (F::*pf)(int, int) = &F::f; return (f.*pf)(2, 3); } // 123, x86-64 only
struct Abi { long ptr; long adj; };
template <class T> static Abi raw(T p) { Abi a{0, 0}; memcpy(&a, &p, sizeof p); return a; }
int x_abi_fun() { int (Vd::*a)() = &Vb::nx; int (Vb::*v)() = &Vb::v; int (Vb::*n)() = nullptr; return (raw(a).adj == sizeof(Vp)) + 2 * (raw(v).ptr == 1) + 4 * (raw(v).adj == 0) + 8 * (raw(n).ptr == 0); } // 15 (Itanium ABI, x86-64)
int x_abi_bit_cast() { return (int)__builtin_bit_cast(long, &S::y) * 10 + (int)__builtin_bit_cast(long, PM(nullptr)); } // 39 (ABI)
int x_abi_zero_bytes() { long k = 0; PM a; memcpy(&a, &k, sizeof a); return (a == nullptr) + 2 * (a == &S::x); } // 2 (ABI), zero bytes are the first member
