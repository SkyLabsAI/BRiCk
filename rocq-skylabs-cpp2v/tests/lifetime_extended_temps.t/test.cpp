// One function for each shape of a temporary that a declaration keeps alive
// (https://eel.is/c++draft/class.temporary#6). The part of namespace std is
// here so that the output does not depend on the standard library.
namespace std {
using size_t = decltype(sizeof(0));
template <class E> class initializer_list {
    const E *b; size_t n;
    constexpr initializer_list(const E *b, size_t n) : b(b), n(n) {}
public:
    constexpr initializer_list() : b(nullptr), n(0) {}
    constexpr size_t size() const { return n; }
    constexpr const E *begin() const { return b; }
    constexpr const E *end() const { return b + n; }
};
}
struct S { int x; ~S() {} };
struct T { int x; int a[2]; };
struct B { int x; };
struct D : B { int y; };
struct W { const int &r; };
struct WW { W w; const S &s; };
struct Dflt { const int &r = 5; };
struct DfltIn { int n; Dflt d; };
// Clang records the data member, not a variable, for these two.
struct CtorDflt { W w{6}; CtorDflt() {} };
struct NestedDflt { Dflt d{}; };
// The three uses in [shared] share the nodes of this initializer: Clang records
// the variable of the last one.
struct SharedDflt { Dflt d{}; };
struct P { int a, b; };
struct R { int v[2]; const int *begin() const { return v; } const int *end() const { return v + 2; } ~R() {} };
struct RR { R r; const R &get() const { return r; } ~RR() {} };
S mk(int); P mkP(); RR mkRR(); R mkR(const S &);
struct Conv { operator S() const; };

void direct() {
    const int &r = 5;
    int &&q = 7;
    const S &s = S{6};
    const S &t = mk(1);
    const S &u = {8};
    const int &v{9};
    const S &w = Conv();
}
void member() {
    const int &r = T{9}.x;
    int &&q = T{9}.a[1];
}
void base() {
    const B &b = D{};
    const int &c = static_cast<const B &>(D{}).x;
}
void casts() {
    const S &s = static_cast<const S &>(S{1});
    const S &t = (const S &)S{2};
    S &&u = const_cast<S &&>(S{3});
}
void cond(bool b) {
    const S &s = b ? S{1} : S{2};
    const int &r = b ? T{1}.x : T{2}.x;
    const S &g = b ? static_cast<S &&>(S{1}) : static_cast<S &&>(S{2});
}
void comma() {
    const S &s = (0, S{3});
    const int &r = (0, T{4}.x);
}
void aggregate() {
    W w{12};
    WW ww{{1}, S{2}};
    W arr[2] = {{3}, {4}};
    const W &rw = W{5};
}
void default_member() {
    Dflt d{};
    Dflt e = {};
    DfltIn i{1, {}};
    DfltIn j{1};
}
void member_owner() {
    CtorDflt c;
    NestedDflt n{};
    static NestedDflt s{};
}
void shared() {
    const SharedDflt &a = SharedDflt{};
    static const SharedDflt &s = SharedDflt{};
    const SharedDflt &b = SharedDflt{};
    new SharedDflt{};
}
void arrays() {
    const int (&a)[2] = {1, 2};
    std::initializer_list<int> l = {1, 2, 3};
    const std::initializer_list<int> &m = {4, 5};
}
void bindings() {
    auto &&[a, b] = mkP();
    const auto &[c, d] = P{1, 2};
}
void range() { for (int v : {1, 2, 3}) (void)v; for (int v : mkRR().r) (void)v; for (int v : mkR(S{1})) (void)v; for (const long &v : {1, 2}) (void)v; }
void statics() {
    static const int &r = 13;
    static const S &s = S{14};
    static W w{15};
    static Dflt d{};
    thread_local const int &t = 16;
    thread_local Dflt u{};
}
void control(bool b) { if (const S &s = mk(1); b) (void)s.x; if (const int &r = 3) (void)r; while (const int &r = 0) (void)r; for (const S &s = S{1}; const bool &c = false;) (void)s.x; switch (const int &r = 1) { default:; } }
void lambda() {
    auto f = [&r = static_cast<const int &>(5)] { return r; };
    auto g = [] { const S &s = S{1}; return s.x; };
    (void)f;
    (void)g;
}
const int &g_ref = 10;
const S &g_ref_class = S{11};
W g_agg{17};
Dflt g_dflt{};
thread_local const int &t_ref = 14;
inline const int &i_ref = 18;
template <class X> const X &tmpl_ref = X{};
const S &use_tmpl = tmpl_ref<S>;
struct Stat { static const int &m; static inline const S &n = S{19}; };
const int &Stat::m = 20;
constexpr const int &cx_ref = 21;
template <class X> int tmpl() { const X &x = X{1}; const int &r = 5; static const X &y = X{2}; return x.x + r + y.x; }
int use() { return tmpl<S>(); }
