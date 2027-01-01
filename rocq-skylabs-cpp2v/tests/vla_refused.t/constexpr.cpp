// With Clang 22.1.8, the value of [constant] is 1 in each case. With GCC 14 and
// 15.2, it is 2 in each case except 9, where it is 1.
#if CASE == 1
constexpr int f(int n) { sizeof(sizeof(int[n++])); return n; }
#elif CASE == 2 // The declaration evaluates the bound, but not in a constant.
constexpr int f(int n) { int(*p)[n++] = nullptr; return n; }
#elif CASE == 3 // An implicit specialization
template <class T> constexpr T f(T n) { sizeof(sizeof(int[n++])); return n; }
#elif CASE == 4 // A lambda is implicitly constexpr.
constexpr auto f = [](int n) { sizeof(sizeof(int[n++])); return n; };
#elif CASE == 5
constexpr auto f = [](auto n) { sizeof(sizeof(int[n++])); return n; };
#elif CASE == 6
struct C {
    unsigned long a;
    int b = 0;
    constexpr C(int n) : a(sizeof(sizeof(int[n++]))) { b = n; }
};
constexpr int f(int n) { return C(n).b; }
#elif CASE == 7
struct D {
    int &r;
    constexpr ~D() { sizeof(sizeof(int[r++])); }
};
constexpr int f(int n) { { D d{n}; } return n; }
#elif CASE == 8
constexpr int g(int &n) { return ++n; }
constexpr int f(int n) { sizeof(sizeof(int[g(n)])); return n; }
#elif CASE == 9 // The evaluation does not reach the bound.
constexpr int f(int n) { if (n == 5) sizeof(sizeof(int[n++])); return n; }
#elif CASE == 10 // Clang evaluates a copy of the lambda, which no declaration has.
template <class T>
concept C = [](T n) { sizeof(sizeof(int[n++])); return n; }(1) == 1;
constexpr int f(int n) { return C<int> ? 1 : 2; }
#elif CASE == 11 // C++23: a variable-length array in a constexpr function
constexpr int f(int n) { int a[n++]; return n; }
#endif
template <int N> struct S { char c[N]; };
int constant() { return sizeof(S<f(1)>); }
