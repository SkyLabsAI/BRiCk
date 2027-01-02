namespace N {
template<class T, class U = decltype([] { return 1; })> struct TD { U u; };
}
namespace N {
template<class T, class U = decltype([] { return 1; })> struct TE { U u; };
}
N::TD<int> td;
N::TE<int> te;

template<class F> int count() { static int n; return ++n; }
int test() {
    int x = count<decltype(td.u)>();
    int y = count<decltype(te.u)>();
    return x * 10 + y;
}

template<class T> struct Tag {};
void nested(Tag<decltype(td.u)>, void (*)() noexcept) {}

template<class T> struct S {
    int f(int x = [] { return 1; }()) { return x; }
    int g(int x = [] { return 2; }()) { return x; }
    S(int x = [] { return 3; }()) {}
};
int defaults() { S<int> s; return s.f() + s.g(); }

namespace Blocks { using A = decltype([] {}); }
namespace Blocks { using B = decltype([] {}); }
template<class F> static int local() { return 7; }
int both() { return local<Blocks::A>() + local<Blocks::B>(); }
