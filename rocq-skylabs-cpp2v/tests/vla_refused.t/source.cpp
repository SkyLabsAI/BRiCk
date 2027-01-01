// The result of [test] is 1 with Clang 22.1.8 in each case but 9 and 19. With GCC 12 to
// 15 at -O2, it is 2 or 3, and 7 for case 15. For case 9, Clang evaluates the bound two
// times, and GCC one time. For cases 14 and 18, [f(3, nullptr)] is 1 with Clang and 0
// with GCC 13 to 15.
int calls = 1;
struct N { static int next() { return ++calls; } };
thread_local int counter = N::next();
struct P { int x; };
template <unsigned long K> struct S { int q; };
template <class T, unsigned long K = sizeof(int (*)[T::next()])> struct A { int q; };
template <class T> int in_template();
int f(int n, int *p) {
#if CASE == 1
    unsigned long k = sizeof(sizeof(int[n++]));
#elif CASE == 2
    unsigned long k = alignof(int[n++]);
#elif CASE == 3
    bool k = noexcept(sizeof(int[n++]));
#elif CASE == 4
    decltype(sizeof(int[n++])) k;
#elif CASE == 5
    int a[sizeof(int (*)[n++])];
#elif CASE == 6
    S<sizeof(int (*)[n++])> s;
#elif CASE == 7 // The evaluation does not reach the bound.
    bool k = false && sizeof(sizeof(int[n++]));
#elif CASE == 8
    alignas(sizeof(int (*)[n++])) int k;
#elif CASE == 9 // GCC evaluates the bound one time.
    decltype(nullptr) a[2] = {};
    for (int (*q)[n++] : a) ;
#elif CASE == 10
    static_assert(sizeof(int (*)[n++]) == 8);
#elif CASE == 11 // A default argument of a template
    unsigned long k = sizeof(A<N>); n = calls;
#elif CASE == 12
    n = in_template<N>();
#elif CASE == 13
    auto l = [](auto x) { int (*g)(S<sizeof(int (*)[x.next()])> *) = nullptr; return calls; }; n = l(N{});
#elif CASE == 14 // No side effect. GCC reads [*p], and concludes that [p] is not null.
    unsigned long k = sizeof(int (*)[sizeof(int[n]) + *p]); return p == nullptr;
#elif CASE == 15 // GCC executes the statement.
    unsigned long k = sizeof(int (*)[({ return 7; 5; })]);
#elif CASE == 16 // For Clang, [a] is no variable-length array.
    int a[({ typedef int T[n++]; 5; })];
#elif CASE == 17 // GCC calls the initializer of [counter].
    unsigned long k = sizeof(int (*)[counter]); return calls;
#elif CASE == 18 // No side effect, as in case 14
    unsigned long k = sizeof(int (*)[P{*p}.x]); return p == nullptr;
#elif CASE == 19 // Not for GCC. Clang evaluates the bound two times in a virtual call.
    struct A { virtual int a() { return 0; } };
    struct B { virtual int f(int n, int *p) = 0; };
    struct C : A, B { int f(int n, int p[n++]) override { return n; } } c;
    return static_cast<B &>(c).f(1, nullptr);
#endif
    return n;
}
template <class T> int in_template() {
    int (*g)(S<sizeof(int (*)[T::next()])> *) = nullptr; // a parameter of a function type
    struct L : S<sizeof(int (*)[T::next()])> { int z; }; // a base class
    unsigned long k = sizeof(L);
    return calls;
}
int test() { return f(1, nullptr); }
