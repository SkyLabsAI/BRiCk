/* The GNU operator `a ?: b`. Each function <<same_*>> has one meaning in Clang
   and in GCC, and each function <<differ_*>> has two. The assertions hold for
   the compiler that compiles the file. */
template <typename A, typename B> constexpr bool eq = false;
template <typename A> constexpr bool eq<A, A> = true;
#ifdef __clang__
#define TYPE(e, clang, gcc) static_assert(eq<decltype((e)), clang>)
#else
#define TYPE(e, clang, gcc) static_assert(eq<decltype((e)), gcc>)
#endif
#define SAME(e, t) TYPE(e, t, t); (void)(e)
#define DIFFER(e, clang, gcc) TYPE(e, clang, gcc); (void)(e)

enum E { e0, e1 };
struct Bits { int b : 3; unsigned u : 3; };
struct C { C(); C(const C &); C(C &&); explicit operator bool() const; };
struct D : C {};
struct ToBool { operator bool() const; };
struct ToC { explicit operator bool() const; operator C &&(); };
typedef const char *Str;
typedef decltype(nullptr) Null;
int f();
bool fb();

void same_lvalue(int &a, int &b) { SAME(a ?: b, int &); }
void same_const_lvalue(const int &a, const int &b) { SAME(a ?: b, const int &); }
void same_xvalue(int &&a, int &&b) { SAME(static_cast<int &&>(a) ?: static_cast<int &&>(b), int &&); }
void same_prvalue(int a) { SAME(a ?: 3, int); }
void same_call() { SAME(f() ?: 3, int); }
void same_wider(int a) { SAME(a ?: 3L, long); }
void same_double() { SAME(f() ?: 2.5, double); }
void same_promotion(bool a, char c) { SAME(a ?: 3, int); SAME(a ?: c, int); }
void same_string(Str s) { SAME(s ?: "[]", Str); }
void same_pointers(int *p, const int *q) { SAME(p ?: q, const int *); SAME(p ?: nullptr, int *); }
void same_class(C &a, C &b) { SAME(a ?: b, C &); SAME(a ?: C(), C); SAME(C() ?: C(), C); }
/* The conversion to <<bool>> cannot change the location of [a]. */
C &ref();
struct Member { C c; C cs[2]; C *p; C &self(C &b) { SAME(c ?: b, C &); return c ?: b; } };
void same_class_base(C &a, D &b) { SAME(a ?: b, C &); SAME(b ?: a, C &); }
void same_class_const(const C &a) { SAME(a ?: C(), const C); }
void same_nullptr(Null &a, Null &b) { SAME(a ?: b, Null &); SAME(a ?: nullptr, Null); }
void same_class_call(C &b) { SAME(ref() ?: b, C &); SAME(C() ?: b, C); }
void same_class_member(Member &a, C &b) { SAME(a.c ?: b, C &); SAME(a.cs[1] ?: b, C &); }
void same_nested(int a, int b) { SAME((a ?: 1) ?: (b ?: 2), int); }

void differ_bool(bool a) { DIFFER(a ?: false, int, bool); }
void differ_bool_call() { DIFFER(fb() ?: false, int, bool); }
void differ_char(char a) { DIFFER(a ?: 'x', int, char); }
void differ_short(short a, const short &b) { DIFFER(a ?: b, int, const short &); }
void differ_enum(E a) { DIFFER(a ?: e1, int, E); }
void differ_conversion(bool a, ToBool b) { DIFFER(a ?: b, int, bool); }
void differ_const(int &a, const int &b) { DIFFER(a ?: b, int, const int &); }
void differ_const_first(const int &a, int &b) { DIFFER(a ?: b, int, const int &); }
void differ_const_pointer(int *&a, int *const &b) { DIFFER(a ?: b, int *, int *const &); }
void differ_array(int (&a)[2], const int (&b)[2]) { DIFFER(a ?: b, const int *, const int(&)[2]); }
void differ_base(const C &a, D &&b) { DIFFER(static_cast<D &&>(b) ?: a, const C &, const C); }
void differ_nullptr(Null &a, const Null &b) { DIFFER(a ?: b, Null, const Null &); }
/* Clang copies the result from [a], and GCC moves it. */
void differ_class_const(C &a, const C &b) { SAME(static_cast<C &&>(a) ?: b, const C); SAME(C() ?: b, const C); }
void differ_class_conversion(ToC &a, const C &b) { SAME(a ?: b, const C); SAME(b ?: a, const C); }
/* GCC reads [a] two times. */
void differ_volatile(volatile int &a) { SAME(a ?: 3, int); }
/* GCC ignores the integral promotion of a bit-field. */
void differ_bitfield(Bits &x, int a) { (void)(a ?: x.u); (void)(x.u ?: a); (void)(x.b ?: x.b); }
/* The conversion to <<bool>> can change [p] or [i]. Then GCC gives another object. */
void differ_class_pointer(C *&p, C &b) { SAME(*p ?: b, C &); }
void differ_class_index(C *a, int &i, C &b) { SAME(a[i] ?: b, C &); }
void differ_class_arrow(Member *&m, C &b) { SAME(m->c ?: b, C &); }
__attribute__((pure)) C &pure_ref(C *p);
void differ_class_pure(C *&p, C &b) { SAME(pure_ref(p) ?: b, C &); }
struct Ref { C &c; };
void differ_class_binding(Ref &r, C &b) { auto &[c] = r; SAME(c ?: b, C &); }
/* The result is not used: GCC reads only [a], and Clang also reads the result. */
void differ_volatile_unused(volatile int &a, volatile int &b) { SAME(a ?: b, volatile int &); }
int differ_sizeof() { return sizeof(true ?: false); }
void overloaded(int) noexcept;
void overloaded(bool);
bool differ_noexcept() { return noexcept(overloaded(true ?: false)); }
void default_arg(int = (overloaded(true ?: false), 0)) noexcept;
struct Default { int n = (overloaded(true ?: false), 0); };
using Defaults = Default[2];
bool differ_noexcept_default_arg() { return noexcept(default_arg()); }
bool differ_noexcept_default_init() { return noexcept(Default{}); }
bool differ_noexcept_array() { return noexcept(Defaults{}); }
