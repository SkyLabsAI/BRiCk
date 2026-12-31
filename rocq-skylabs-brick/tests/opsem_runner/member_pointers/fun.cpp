// Pointers to member functions and calls. Claude (an AI) wrote this file.
extern "C" int printf(const char *, ...);
struct Big { int a, b, c; Big(int x) : a(x), b(x + 1), c(x + 2) {} Big(const Big &o) : a(o.a), b(o.b), c(o.c) {} ~Big() { a = 0; } };
struct Pod { int a, b; };
struct S {
  int x;
  int get() { return x; }
  int geti(int k) { return x * 10 + k; }
  int over(int) { return 1; }
  int over(long) { return 2; }
  int cget() const { return x + 1; }
  int vget() volatile { return 4; }
  int both() { return 1; }
  int both() const { return 2; }
  int lref() & { return 3; }
  int rref() && { return 4; }
  int nx() noexcept { return x + 5; }
  void set(int k) { x = k; }
  int &ref() { return x; }
  int &&xref() { return static_cast<int &&>(x); }
  Big big(int k) { return Big(x + k); }
  Pod pod(int k) { return Pod{x, k}; }
  int take(Big b, Pod p) { return b.a * 100 + p.b; }
  int refp(int &r) { r += x; return r; }
  int var(int n, ...) { __builtin_va_list ap; __builtin_va_start(ap, n); int r = 0; for (int i = 0; i < n; i++) r += __builtin_va_arg(ap, int); __builtin_va_end(ap); return r + x; }
  int operator+(int k) { return x + k; }
  explicit operator int() { return x + 7; }
  static int st(int k) { return k + 1; }
  int rec(int n, int (S::*pf)(int)) { return n == 0 ? x : (this->*pf)(n); }
  auto dflt(int a, int b = 3) { return a * b; }
};
int f_dot() { S s{3}; int (S::*pf)() = &S::get; return (s.*pf)(); }                   // 3
int f_arrow() { S s{3}; S *q = &s; int (S::*pf)() = &S::get; return (q->*pf)(); }      // 3
int f_arg() { S s{3}; int (S::*pf)(int) = &S::geti; return (s.*pf)(4); }              // 34
int f_direct() { S s{3}; return (s.*&S::geti)(5); }                                   // 35
int f_over() { S s{3}; int (S::*pf)(int) = &S::over; int (S::*pg)(long) = &S::over; return (s.*pf)(0) * 10 + (s.*pg)(0); } // 12
int f_const() { S s{3}; int (S::*pf)() const = &S::cget; const S &c = s; return (s.*pf)() * 10 + (c.*pf)(); } // 44
int f_volatile() { S s{3}; int (S::*pf)() volatile = &S::vget; return (s.*pf)(); }    // 4
int f_both() { S s{3}; const S &c = s; int (S::*pf)() = &S::both; int (S::*pg)() const = &S::both; return (s.*pf)() * 10 + (c.*pg)(); } // 12
int f_lref() { S s{3}; int (S::*pf)() & = &S::lref; return (s.*pf)(); }               // 3
int f_rref() { S s{3}; int (S::*pf)() && = &S::rref; return (S{1}.*pf)() * 10 + (static_cast<S &&>(s).*pf)(); } // 44
int f_noexcept() { S s{3}; int (S::*pf)() noexcept = &S::nx; int (S::*pg)() = &S::nx; int (S::*ph)() = pf; return (s.*pf)() + (s.*pg)() + (s.*ph)(); } // 24
int f_void() { S s{3}; void (S::*pf)(int) = &S::set; (s.*pf)(9); return s.x; }        // 9
int f_ref() { S s{3}; int &(S::*pf)() = &S::ref; (s.*pf)() = 8; return s.x; }         // 8
int f_xref() { S s{3}; int &&(S::*pf)() = &S::xref; int &&r = (s.*pf)(); r = 6; return s.x; } // 6
int f_big() { S s{3}; Big (S::*pf)(int) = &S::big; Big b = (s.*pf)(2); return b.a * 100 + b.c + (s.*pf)(1).b; } // 512
int f_pod() { S s{3}; Pod (S::*pf)(int) = &S::pod; Pod b = (s.*pf)(2); return b.a * 10 + b.b; } // 32
int f_take() { S s{3}; int (S::*pf)(Big, Pod) = &S::take; Pod p{1, 2}; return (s.*pf)(Big(4), p); } // 402
int f_refp() { S s{3}; int (S::*pf)(int &) = &S::refp; int k = 4; (s.*pf)(k); return k; } // 7
int f_variadic() { S s{3}; int (S::*pf)(int, ...) = &S::var; return (s.*pf)(3, 1, 2, 3); } // 9
int f_operator() { S s{3}; int (S::*pf)(int) = &S::operator+; return (s.*pf)(4); }    // 7
int f_conv() { S s{3}; int (S::*pf)() = &S::operator int; return (s.*pf)(); }         // 10
int f_static() { int (*pf)(int) = &S::st; return pf(4); }                             // 5
int f_pass() { S s{3}; return s.rec(2, &S::geti); }                                   // 32
int f_deduced() { S s{3}; int (S::*pf)(int, int) = &S::dflt; return (s.*pf)(2, 5); }  // 10
int f_temp() { int (S::*pf)() = &S::get; return (S{6}.*pf)(); }                       // 6
int f_table() { int (S::*t[2])() = {&S::get, &S::nx}; S s{3}; int r = 0; for (auto pf : t) r = r * 10 + (s.*pf)(); return r; } // 38
int f_ret(bool b) { return b; }
typedef int (S::*PF)(int);
PF f_pick(bool b) { return b ? &S::geti : &S::operator+; }
int f_return() { S s{3}; return (s.*f_pick(true))(1) * 10 + (s.*f_pick(false))(1); }  // 314
int f_sizeof() { return sizeof(int (S::*)()) == 2 * sizeof(__PTRDIFF_TYPE__); }        // 1
struct T { template <class A> int t(A a) { return a + (int)sizeof(A); } };
int f_template_member() { T t; int (T::*pf)(int) = &T::t<int>; int (T::*pg)(long) = &T::t<long>; return (t.*pf)(1) * 100 + (t.*pg)(1); } // 509
template <class A> struct W { A a; A get() { return a; } };
int f_class_template() { W<int> w{4}; int (W<int>::*pf)() = &W<int>::get; return (w.*pf)(); } // 4
template <class R, class C, class... A> R invoke(R (C::*pf)(A...), C &c, A... a) { return (c.*pf)(a...); }
int f_invoke() { S s{3}; return invoke(&S::geti, s, 4); }                             // 34
template <int (S::*F)(int)> struct Bound { static int call(S &s, int k) { return (s.*F)(k); } };
int f_template_arg() { S s{3}; return Bound<&S::geti>::call(s, 1); }                  // 31
int f_lambda() { auto l = [](int k) { return k + 1; }; auto pf = &decltype(l)::operator(); return (l.*pf)(4); } // 5
struct Base { int b; int bget() { return b; } };
struct Mid { int pad; };
struct Der : Mid, Base { int d; };
int f_base_object() { Der d; d.b = 5; int (Base::*pf)() = &Der::bget; Der *q = &d; return (d.*pf)() * 10 + (q->*pf)(); } // 55
struct VDer : Mid, virtual Base { int d; };
int f_vbase_object() { VDer d; d.b = 5; int (Base::*pf)() = &Base::bget; return (d.*pf)(); } // 5
union U { int a; int get() { return a; } };
int f_union() { U u{5}; int (U::*pf)() = &U::get; return (u.*pf)(); }                 // 5
struct Inc;
typedef int (Inc::*PInc)();
struct Inc { int k; int get() { return k; } };
int f_incomplete_first() { Inc i{4}; PInc pf = &Inc::get; return (i.*pf)(); }         // 4
struct Priv { static int (Priv::*get())() { return &Priv::secret; } private: int secret() { return 9; } };
int f_private() { Priv p; return (p.*Priv::get())(); }                                // 9
