// Closure types of lambda expressions and local classes, in function
// bodies, default arguments, default member initializers and friend
// functions. cpp2v declares and defines their special members.
struct NC { NC(); NC(const NC&) = delete; NC(NC&&); int x; };
struct NM { NM(); NM(const NM&) = delete; NM(NM&&) = delete; int x; };
void take(int);
int f1(int a, int& r) {
  auto l = [a, &r](int z) { return a + r + z; };
  return l(1);
}
void f2() {
  NC nc;
  auto l = [n = static_cast<NC&&>(nc)]() { return n.x; };
  l();
}
void f3() {
  auto l = [n = NM()]() { return n.x; };
  l();
}
void f4() {
  int arr[3] = {1,2,3};
  auto l = [arr]() { return arr[0]; };
  l();
}
struct S { int m; int g() { auto l = [this]() { return m; }; return l(); } };
auto glob = [v = 3]() { return v; };
void f5(int n = [x = 2]{ return x; }());
struct T { int a; int (*fp)() = []{ return 1; }; int b = [q = 1]{ return q; }(); };
void f6() { auto o = [](int a) { auto i = [a](int b) { return a + b; }; return i(2); }; o(1); }
void f7() { auto g = [](auto x) { return x; }; g(1); }
void f8() { struct L { int x; NC n; }; L l; (void)l; }
template<class U> U f9(U u) { auto l = [u]() { return u; }; return l(); }
int use9() { return f9(1); }
struct F { friend int fr(F) { int a = 1; auto l = [a]{ return a; }; return l(); } };
void loc() { struct L { struct In { int x; }; int y = [q = 1]{ return q; }(); int m() { auto k = [this]{ return y; }; return k(); } }; L l; l.m(); }
template<class T> void tpl(T t) { struct LL { T x; }; auto l = [t]{}; }
template<class T> struct CT { void m(T t) { auto l = [t]{}; l(); } template<class U> void n(U u) { auto l = [u]{}; l(); } };
void useCT() { CT<int> c; c.m(1); c.n(2L); }
constexpr int ce() { auto l = [](int x){ return x; }; return l(3); }
static int sv = ce();
struct Init { int z; Init(int a) : z([a]{ return a; }()) {} };
struct P { int a; int b; };
void gen() { auto g = [](auto x){ auto in = [x]{ return x; }; return in(); }; g(1); g(2L); }
struct Q { int m(int v = [q = 1]{ return q; }()) { return v; } };
int imp(int a, int b) { auto l = [=]() mutable { a++; return a + b; }; auto l2 = l; return l2(); }
template<class... Ts> int pk(Ts... ts) { auto l = [ts...]{ return (ts + ...); }; return l(); }
int usepk() { return pk(1, 2L); }
namespace ns { inline int inl(int a) { auto l = [a]{ return a; }; return l(); } }
extern "C" { inline int ec(int a) { auto l = [a]{ return a; }; return l(); } }
