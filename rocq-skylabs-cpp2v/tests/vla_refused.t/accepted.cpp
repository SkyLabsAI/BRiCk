// cpp2v does not refuse these functions.

// Attributes without a bound, or with a literal bound
struct __attribute__((packed)) P { char a; int b; };
[[nodiscard]] int attributes(int n) {
    int a[3] __attribute__((aligned(sizeof(int[4])))) = {0, 1, 2};
    [[maybe_unused]] int b[3] [[gnu::aligned(sizeof(int[4]))]] = {0, 1, 2};
    switch (a[b[n]]) {
    case 0: n = [&] { return a[n]; }(); [[fallthrough]];
    default: ;
    }
    return a[n];
}

// The AST has the argument of [alignas], and cpp2v prints a check.
int alignas_bound(int n) { alignas(sizeof(int (*)[n++])) int x = 0; return n; }

// A bound without a side effect: GCC does not evaluate it.
constexpr unsigned long pure(int n) { return sizeof(int (*)[n]); }

// Not constexpr
int not_constexpr(int n) { sizeof(sizeof(int[n++])); return n; }

// Clang evaluates the specializations, not the template.
template <class T> constexpr T not_used(T n) { sizeof(sizeof(int[n++])); return n; }
