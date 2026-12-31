// Clang 22.1.8 evaluates the bound in none of these cases, and the result is 1.
// GCC 9.4, 14 and 15.2 evaluate it in each case except 9, and in 8 only since
// GCC 14. The result is 2 or 3.
#define ALIGNED(...) __attribute__((aligned(sizeof(__VA_ARGS__))))
int calls = 0;
int operator""_plus(unsigned long long n) { calls++; return n + 1; }
int f() {
    int n = 1;
#if CASE == 1 // Clang ignores the attribute.
    unsigned long k = sizeof(int __attribute__((aligned(sizeof(int (*)[n++])))));
#elif CASE == 2
    int k = (int __attribute__((aligned(sizeof(int (*)[n++])))))3;
#elif CASE == 3 // Clang does not know the attribute.
    int k __attribute__((unknown(sizeof(int (*)[n++])))) = 0;
#elif CASE == 4
    int g(int) __attribute__((unknown(sizeof(int (*)[n++]))));
#elif CASE == 5
    __attribute__((unknown(sizeof(int (*)[n++]))));
#elif CASE == 6 // Clang keeps only the value of the argument.
    typedef int V __attribute__((vector_size(sizeof(int (*)[n++]))));
#elif CASE == 7
    typedef int V [[using gnu: vector_size(sizeof(int (*)[n++]))]];
#elif CASE == 8
    [[assume(sizeof(int (*)[n++]) == 8)]];
#elif CASE == 9
    [[unknown::unknown(sizeof(int (*)[n++]))]] int k = 0;
#elif CASE == 10 // After macro expansion
    unsigned long k = sizeof(int ALIGNED(int (*)[n++]));
#elif CASE == 11 // The AST has this attribute, but cpp2v also refuses it.
    int k __attribute__((aligned(sizeof(int (*)[n++])))) = 0;
#elif CASE == 12 // A call
    unsigned long k = sizeof(int __attribute__((aligned(sizeof(int (*)[1_plus])))));
    n = calls + 1;
#endif
    return n;
}
