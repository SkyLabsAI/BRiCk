// More rows for pointers to members that need another -std, or that only one compiler accepts. Each row compiles alone, with -DROW_name. Claude (an AI) wrote this file.
// The comment gives the -std, the compilers that accept the row, and the value.
struct S { int x; int y; int get() { return x; } int add(int k) { return x + k; } int nx() noexcept { return y; } };
struct Pd { int p; }; struct Bs { int b0; int b1; int bget() { return b1; } int bnx() noexcept { return b0; } }; struct Dr : Pd, Bs { int d; };
static int trace;
static int mark(int k) { trace = trace * 10 + k; return k; }
template <class A, class B> struct Same { enum { v = 0 }; }; template <class A> struct Same<A, A> { enum { v = 1 }; };

#ifdef ROW_x_arrow_array
int x_arrow_array() { S a[2] = {{1, 2}, {3, 4}}; int S::*pm = &S::y; return a->*pm; } // 2; GCC 12 to 15; Clang 22 rejects
#endif
#ifdef ROW_x_arrow_array_fun
int x_arrow_array_fun() { S a[2] = {{1, 2}, {3, 4}}; int (S::*pf)() = &S::get; return (a->*pf)(); } // 1; GCC 12 to 15; Clang 22 rejects
#endif
#ifdef ROW_x_const_d2b_access
struct Kb { int b; }; struct Kd : Pd, Kb { int d; };
int x_const_d2b_access() { constexpr Kd d{{1}, {2}, 7}; constexpr int Kb::*pb = static_cast<int Kb::*>(&Kd::d); static_assert(static_cast<const Kb &>(d).*pb == 7, ""); return static_cast<const Kb &>(d).*pb; } // 7; Clang (C++17); GCC 12 to 15 reject
#endif
#ifdef ROW_x_const_eq_union
int x_const_eq_union() { union V { int a; int b; }; static_assert(&V::a == &V::b, ""); return 1; } // 1, [expr.eq]/4.5; GCC; Clang rejects, false
#endif
#ifdef ROW_x_const_eq_virtual
int x_const_eq_virtual() { struct V { virtual int f() { return 1; } }; constexpr bool b = &V::f == &V::f; return b; } // unspecified, 1; GCC; Clang rejects
#endif
#ifdef ROW_x_const_consteval
int x_const_consteval() { struct V { int k; consteval int f() const { return k; } }; constexpr V v{4}; constexpr int r = (v.*&V::f)(); return r; } // 4; GCC in C++20 and C++23; Clang only in C++23
#endif
#ifdef ROW_x_pmf_to_fun
int x_pmf_to_fun() { S s{1, 2}; int (S::*pf)(int) = &S::add; typedef int (*F)(S *, int); F f = (F)(s.*pf); return f(&s, 4); } // 5, GCC extension (bound pointer to member function)
#endif
#ifdef ROW_x_pmf_to_fun_const
int x_pmf_to_fun_const() { S s{1, 2}; typedef int (*F)(S *, int); F f = (F)&S::add; return f(&s, 4); } // 5, GCC extension
#endif
#ifdef ROW_x_pmf_to_fun_virtual
struct V { virtual int f() { return 1; } }; struct W : V { int f() override { return 2; } };
int x_pmf_to_fun_virtual() { W w; V *q = &w; int (V::*pf)() = &V::f; typedef int (*F)(V *); F f = (F)(q->*pf); return f(q); } // 2, GCC extension
#endif
#ifdef ROW_x_cpp14_noexcept_type
int x_cpp14_noexcept_type() { return Same<int (S::*)() noexcept, int (S::*)()>::v + 2 * Same<decltype(&S::nx), int (S::*)()>::v; } // 3 in C++14, 0 since C++17
#endif
#ifdef ROW_x_cpp14_noexcept_drop
int x_cpp14_noexcept_drop() { S s{1, 2}; int (S::*a)() = &S::nx; int (S::*b)() noexcept = a; return (s.*b)(); } // 2; an error in each -std ([except.spec]/5 in C++14, no conversion since C++17); GCC accepts it in C++14
#endif
#ifdef ROW_x_cpp14_order
static S gs = {1, 2}; static S &obj() { mark(1); return gs; } static int S::*pm() { mark(2); return &S::x; } static int (S::*pf())(int) { mark(2); return &S::add; }
int x_cpp14_order() { trace = 0; (void)(obj().*pm()); (obj().*pf())(mark(3)); return trace; } // 12123 since C++17, unspecified before; GCC and Clang: 12123 also in C++14
#endif
#ifdef ROW_x_cpp14_order_assign
static S gs = {1, 2}; static S &obj() { mark(1); return gs; } static int S::*pm() { mark(2); return &S::x; }
int x_cpp14_order_assign() { trace = 0; obj().*pm() = mark(3); return trace; } // 312 since C++17, unspecified before; in C++14: GCC 123, Clang 312
#endif
#ifdef ROW_x_cpp17_const_ref_rvalue
struct R { int k; int f() const & { return k; } };
int x_cpp17_const_ref_rvalue() { int (R::*pf)() const & = &R::f; return (R{3}.*pf)(); } // 3, an error before C++20 (P0704); but GCC and Clang accept it
#endif
#ifdef ROW_x_cpp23_explicit_object
struct E { int k; int f(this E &self, int j) { return self.k + j; } };
int x_cpp23_explicit_object() { E e{3}; int (*pf)(E &, int) = &E::f; return pf(e, 4) * 10 + Same<decltype(&E::f), int (*)(E &, int)>::v; } // 71, C++23, &E::f is not a pointer to member; GCC 14 and 15, Clang
#endif
#ifdef ROW_x_cpp23_static_call
struct E { static int operator()(int j) { return j + 1; } static int operator[](int j) { return j + 2; } };
int x_cpp23_static_call() { int (*pf)(int) = &E::operator(); int (*pg)(int) = &E::operator[]; return pf(4) * 10 + pg(4); } // 56, C++23; GCC 13 to 15, Clang
#endif
#ifdef ROW_x_cpp23_auto_cast
int x_cpp23_auto_cast() { S s{1, 2}; int S::*pm = &S::y; auto(s.*pm); return auto(s.*pm) + s.*auto(pm); } // 4, C++23
#endif
#ifdef ROW_x_cpp23_const_uninit
constexpr int help() { S s{1, 2}; int S::*pm; pm = &S::y; static constexpr int S::*ps = &S::x; return s.*pm * 10 + s.*ps; }
int x_cpp23_const_uninit() { constexpr int r = help(); return r; } // 21, C++23, a static constexpr variable in a constexpr function; GCC 13 to 15, Clang
#endif
#ifdef ROW_x_nttp_b2d_cast
template <int Dr::*P> int rd(Dr &d) { return d.*P; }
int x_nttp_b2d_cast() { Dr d{}; d.b1 = 3; return rd<static_cast<int Dr::*>(&Bs::b1)>(d); } // 3, valid since C++17; Clang; GCC 12 to 15 reject
#endif
#ifdef ROW_x_cond_b2d_noexcept
int x_cond_b2d_noexcept() { Dr d{}; d.b1 = 3; int k = 0; int (Bs::*a)() noexcept = &Bs::bnx; int (Dr::*b)() = &Bs::bget; auto c = k ? a : b; return (d.*c)() * 10 + Same<decltype(c), int (Dr::*)()>::v; } // 31, composite type of [conv.mem] and [conv.fctptr]; Clang; GCC only in C++14
#endif
#ifdef ROW_x_eq_b2d_qual
int x_eq_b2d_qual() { const int Bs::*a = &Bs::b1; int Dr::*b = &Bs::b1; return a == b; } // 1, composite type with both a qualification and a class conversion
#endif
#ifdef ROW_x_flexible_array
struct F { int n; int a[]; }; static F gf = {1, {4, 5}};
int x_flexible_array() { int (F::*pa)[] = &F::a; return (gf.*pa)[1]; } // 5, GNU
#endif
#ifdef ROW_x_restrict_fun
struct R { int k; int f() __restrict { return k; } };
int x_restrict_fun() { R r{4}; int (R::*pf)() __restrict = &R::f; return (r.*pf)(); } // 4, GNU
#endif
#ifdef ROW_x_weak_null
struct W { int k; __attribute__((weak)) int f(); };
int x_weak_null() { int (W::*pf)() = &W::f; return pf == nullptr; } // 1, GNU, a weak function without a definition
#endif
#ifdef ROW_x_traits
union U { int u; }; enum E { e };
int x_traits() { return __is_member_pointer(int S::*) + 2 * __is_member_object_pointer(int S::*) + 4 * __is_member_function_pointer(int (S::*)()) + 8 * __is_member_function_pointer(int S::*); } // 7, builtins; GCC 14 and 15, Clang
#endif
#ifdef ROW_x_interconvertible
int x_interconvertible() { return __builtin_is_pointer_interconvertible_with_class(&S::x) + 2 * __builtin_is_pointer_interconvertible_with_class(&S::y); } // 1, a GCC builtin
#endif
#ifdef ROW_x_corresponding
struct S2 { int a; int b; float c; };
int x_corresponding() { return __builtin_is_corresponding_member(&S::y, &S2::b) + 2 * __builtin_is_corresponding_member(&S::x, &S2::b); } // 1, a GCC builtin
#endif
#ifdef ROW_x_atomic_member
struct A { _Atomic(int) k; };
int x_atomic_member() { A a; _Atomic(int) A::*pm = &A::k; a.*pm = 4; a.*pm += 1; return a.*pm; } // 5, a Clang extension in C++
#endif
