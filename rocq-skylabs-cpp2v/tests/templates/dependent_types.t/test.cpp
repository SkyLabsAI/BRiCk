/* The AST of a template does not have the implicit conversions of an
   expression with a dependent type. The type checker must accept it. */
int g(int);
struct S { int n; const int m() const; const bool b() const; };
extern S s;
template <typename T> struct V { T a; int i; T *p; V(T); T get(); operator bool(); };

/* Initialization */
template <int X> int return_value() { return X; }
template <typename T> T return_from_int() { return 0; }
template <typename T> int return_to_int(T t) { return t; }
template <typename T> T return_same(T t) { return t; }
template <typename T, typename U> T return_other(U t) { return t; }
template <typename T, typename U> T *return_pointer(U *t) { return t; }
template <typename T> void variables(T t) {
  T x = t; T y = 1; int z = t; const T &r = t; T *p = &t; T a = 1, b = a;
}
template <int N> void array() { char s[N] = "abc"; int a[N]; }
template <typename T> void strings() { T s[4] = "abc"; T u[] = "abc"; const T c[5] = "abc"; const T *p = "abc"; }
template <typename T> void calls(T t) { g(t); g(3); V<T> v(t); v.get(); return_same<T>(t); }

/* Conditions */
template <typename T> void if_and_loops(T t) {
  if (t) t--;
  for (; t;) t--;
  do t--; while (t);
  while (t) t--;
  while (t < 3) { T x = 3; if (x == t) break; }
  while (T x = t) { t = x; }
}
template <typename T> void while_pointer(T *t) { while (t) t++; }
template <typename T> void while_class(V<T> v) { while (v) { v.get(); T x = v.a; } }
template <int N> void while_value(int i) { while (i < N) i++; while (N) ; }
template <typename T> int switch_type(T t) { switch (t) { case 1: return 1; default: return t; } }
template <typename T> int switch_member(V<T> t) { switch (t.a) { case 1: return 1; } return 0; }
template <int N> int switch_value(int t) {
  switch (t) { case N: return N; case N + 1: return 3; }
  switch (N) { case 1: return 2; }
  return 0;
}

/* Operators */
template <typename T> int conditional_int(T b) { return b ? 1 : 2; }
template <typename T> T conditional(bool b, T t, T u) { return b ? t : u; }
template <int N> int conditional_value(bool b) { return b ? N : 0; }
template <int N> int gnu_conditional_value() { return N ?: 1; }
template <typename T> T gnu_conditional(T t, T u) { return t ?: u; }
template <typename T> T *gnu_conditional_pointer(T *t, T *u) { return t ?: u; }
template <typename T> int gnu_conditional_int(T t) { return t ?: 3; }
template <typename T> bool logical(T b) { return b && b || !b; }
template <typename T> T cast(int t) { return static_cast<const T>(t); }

/* No operand has its implicit conversions if one operand is type-dependent. */
template <typename T> void assignments(T *p, T *q, T t, int i) {
  while (p) { p = q; break; }
  while (p != q && i) { *p = *q; ++p; q++; p += i; p -= 1; }
  p = 0; p = nullptr; p = q + i; p = i + q; *p = 3; p[i] = q[0]; i = *p; i += t; t = i; i = p - q;
}
template <typename T> void pointers(T *p, T *q, int i, bool b) {
  while (+p) break;
  while (!p) p++;
  if (i && p || !b) i++;
  p = b ? p : q; p = b ? p : nullptr; p = p ?: q; i = p ? 1 : 2;
  delete p; p = new T[i]; p = new T(*q); delete[] p;
}
template <typename T> T return_nothing(bool b) { while (b) return; return T(); }
template <typename T> void members(T *p, int V<T>::*mp) {
  while (p) { auto q = &p->n; auto r = &V<T>::i; p = &*p; p = p->next; break; }
  while (int i = g(p->n)) { g(sizeof(T) + p->size()); T x = {p->a, i}; }
}
/* The calls return a prvalue of type <<const int>> or <<const bool>>. */
template <typename T> void const_calls(T t, T *p) {
  t + s.m(); s.m() + t; t = t + s.m(); g(t + s.m()); p[s.m()]; while (t && s.b()) t--; while (t < s.m()) t++;
}
template <typename T> void bindings(T (&a)[2], T &t) { auto [x, y] = a; auto &[u, w] = t; x = u; }

/* Statement expressions */
template <typename T> int statement_expression() { return ({ T x = 3; x; }); }
template <typename T> void statement_expression_void(T t) { ({ t; }); g(({ int x = 3; x; })); }

template <typename T> struct M {
  T t; int i;
  M(T u) : t(u), i(u) {}
  int f() { while (t) { i = t; } return t; }
  void h(T x) { t = x; i = 3; }
  ~M() { while (i) i--; }
};
struct Base { int d; };
template <typename T> struct Derived : Base {
  T t; int k; Derived *next;
  /* <<this->d>> has the type <<int>>, but is type-dependent. */
  void f() { while (d) { k = d; d++; d = k; } switch (d) { case 1: k = d; } }
  int g(Derived &o) { while (next) next = next->next; *this = o; return o.d; }
};
