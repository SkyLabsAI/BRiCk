namespace {
struct T { int n; };
T x{5};
int f() { return x.n; }
}
static inline int h() { return f(); }
inline int shared() { return h(); }
