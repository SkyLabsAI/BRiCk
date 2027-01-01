/* The two compilers evaluate these expressions in the same way. cpp2v supports
   each shape. */
struct X {
  int v;
  X *self;
  X(int v) : v(v), self(this) {}
  X(const X &o) : v(o.v), self(this) { ++copies; }
  X(X &&o) : v(o.v), self(this) { ++moves; o.v = -1; }
  ~X() { ++dtors; }
  explicit operator bool() const { ++tests; return v; }
  static int copies, moves, dtors, tests;
};
int X::copies, X::moves, X::dtors, X::tests;
int calls;
int f(int n) { ++calls; return n; }
X &ref(X &x) { ++calls; return x; }
X make(int n) { ++calls; return X(n); }
#define COUNT(expected, e) \
  { X::copies = X::moves = X::dtors = X::tests = calls = 0; { e; } \
    if (X::copies * 10000 + X::moves * 1000 + X::dtors * 100 + X::tests * 10 + calls != expected) return __LINE__; }
int main() {
  int i = 5, z = 0;
  X a(1), b(2), n(0);
  const X c(1);
  if (&(i ?: z) != &i || &(z ?: i) != &i || &(a ?: b) != &a || &(n ?: b) != &b) return __LINE__;
  COUNT(1, if ((f(5) ?: 3) != 5) return __LINE__);
  COUNT(2, if ((f(0) ?: f(3)) != 3) return __LINE__);
  COUNT(11, if (&(ref(a) ?: b) != &a) return __LINE__);
  COUNT(10110, X d = a ?: X(7); if (d.v != 1 || d.self != &d) return __LINE__);
  COUNT(10110, X d = c ?: X(7); if (d.v != 1 || d.self != &d) return __LINE__);
  COUNT(110, X d = n ?: X(7); if (d.v != 7 || d.self != &d) return __LINE__);
  COUNT(1211, X d = make(1) ?: X(7); if (d.v != 1 || d.self != &d) return __LINE__);
  COUNT(212, X d = make(0) ?: make(7); if (d.v != 7) return __LINE__);
  COUNT(0, (z ?: i) = 8; if (i != 8) return __LINE__);
  return 0;
}
