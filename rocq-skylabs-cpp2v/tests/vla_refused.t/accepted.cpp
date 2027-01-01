// cpp2v does not refuse these functions.

// Attributes without a bound, or with a constant bound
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

// Declarations that evaluate the bound
int g(int &);
void declarations(int n, int (*param)[n++]) {
    int a[n++];
    int b[3][g(n)];
    int (*p)[g(n)] = nullptr;
    typedef int A[g(n)];
    using B = int (*)[n++];
    A *q; B s;
    for (int i = 0; i < n; i++) { int c[g(n)]; c[0] = a[0] + (*p)[1]; }
    auto l = [](int m, int (*x)[m++]) { int d[g(m)]; d[0] = 1; };
}
template <class T> void in_template(T n) { int a[n++]; typedef int B[g(n)]; }
template void in_template(int);

// The name of a local variable: GCC does not evaluate it.
constexpr unsigned long name(int n) { return sizeof(int (*)[n]) + sizeof(sizeof(int[n])); }
unsigned long name_cast(int n, void *p) { return sizeof(*(int (*)[n])p); }
int name_in_expression(int n) { return ({ int a[n]; a[0] = n; a[0]; }); }

// Not an array type
int *new_array(int n) { return new int[n++]; }
