// GCC 12 to 14 can execute the block of [dv] where the program does not, also if the
// program does not call [dv] (SkyLabsAI/BRiCk#800).
#define BODY { T q, r; asm("cltd; idivl %3" : "=a"(q), "=&d"(r) : "0"(x), "r"(y)); return q; }
typedef int T;
#if CASE == 1
int dv(int x, int y) BODY
#elif CASE == 2 // A function of a system header, which GCC can inline
# 100 "system.h" 1 3
struct Base { virtual int dv(int x, int y) = 0; };
struct Derived : Base { virtual void key(); int dv(int x, int y) override BODY };
# 12 "refused.cpp" 2
#elif CASE == 3
template <class T> int dv(T x, T y) BODY
int f(int x, int y) { return dv(x, y); }
#elif CASE == 4
auto dv = [](int x, int y) BODY;
#elif CASE == 5 // Only a type has the lambda.
template <class T> using L = decltype([](T x, T y) BODY);
int f(int x, int y) { return L<int>{}(x, y); }
#elif CASE == 6
template <class T, class F = decltype([](T x, T y) BODY)> struct S { T dv(T x, T y) { return F{}(x, y); } };
int f(int x, int y) { return S<int>{}.dv(x, y); }
#elif CASE == 7 // A default member initializer
struct C { int z = [](int x, int y) BODY(4, 2); };
#elif CASE == 8 // GCC calls [dv] through [weak].
static int dv(int x, int y) BODY
static int weak(int x, int y) __attribute__((weakref("_ZL2dvii")));
#endif
