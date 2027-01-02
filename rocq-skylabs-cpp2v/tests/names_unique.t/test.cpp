template<class T> int q(T) requires (sizeof(T) == 4) { return 1; }
template<class T> int q(T) requires (sizeof(T) == 1) { return 2; }
int qs = q(0) + q('x');

template<class T> struct C {
    C() requires (sizeof(T) == 4) {}
    C() requires (sizeof(T) == 1) {}
    int f() requires (sizeof(T) == 4) { return 1; }
    int f() requires (sizeof(T) == 1) { return 2; }
    int single() requires (sizeof(T) == 4) { return 3; }
    ~C() requires (sizeof(T) == 4) {}
    ~C() requires (sizeof(T) == 1) {}
};
int members() { C<int> c; return c.f() + c.single(); }

template<class T> void accept(void (*)(T)) {}
template<class T> void accept(void (*)(T) noexcept) {}
void a(int) {}
void b(int) noexcept {}
void calls() { accept(a); accept(b); }

template<class T> decltype(auto) deduce(T& x) { return (x); }
template<class T> auto deduce(T& x) { return x; }
int& (*ref)(int&) = &deduce<int>;
int (*val)(int&) = &deduce<int>;

struct Obj { int x; };
template<class T> auto field(T& t) -> decltype(t.x) { return t.x; }
template<class T> auto field(T& t) -> decltype((t.x)) { return t.x; }
int (*get)(Obj&) = &field<Obj>;
int& (*access)(Obj&) = &field<Obj>;

struct S { int a = [] { return 1; }(); };
inline auto S = [] { return 2; };
struct S s;
int result = S();

template<auto V> struct X {};
void nulls(X<(int*)nullptr>) {}
void nulls(X<(char*)nullptr>) {}
void nulls(X<(int Obj::*)nullptr>) {}
void nulls(X<nullptr>) {}

extern "C" int local() {
    struct L { static int g() { return 1; } };
    return L::g();
}

namespace A { extern "C" { int f(int); extern int v; } }
namespace B { extern "C" { int f(int x) { return x; } int v = 1; } }
int g() { return A::f(A::v); }

int forward() {
    struct L;
    struct L { static int m() { return 1; } };
    L l;
    return L::m();
}

template<class T> struct Partial;
template<class T> struct Partial<T*> {
    static int f(T) { return 1; }
    template<class U> static int g(T, U) { return 2; }
};
int partial = Partial<int*>::f(1) + Partial<int*>::g(1, 2);

template<class T> struct Pick;
template<class T> requires (sizeof(T) == 4) struct Pick<T*> {
    static int f() { return 1; }
};
template<class T> requires (sizeof(T) == 1) struct Pick<T*> {
    static int f() { return 2; }
};
template<class T> int pick = 0;
template<class T> requires (sizeof(T) == 4) int pick<T*> = 1;
template<class T> requires (sizeof(T) == 1) int pick<T*> = 1;
int chosen = Pick<int*>::f() + Pick<char*>::f() + pick<int*> + pick<char*>;

template<class T> struct Alloc {
    template<class U> struct rebind { using other = Alloc<U>; };
};
template<class T, class A = Alloc<T>> struct Container {
    using X = typename A::template rebind<T>::other;
    static int f(const X&) { return 1; }
};
int rebind = Container<int>::f(Alloc<int>{});

int i;
void ptr(X<&i>) {}
void ptr(X<static_cast<const int*>(&i)>) {}
template<auto&> struct Ref {};
void reference(Ref<i>) {}
void reference(Ref<static_cast<const int&>(i)>) {}
template<auto&> void ref_arg() {}
template void ref_arg<i>();
template void ref_arg<static_cast<const int&>(i)>();

int a_values[3];
void structural(X<Obj{1}>) {}
void structural(X<Obj{2}>) {}
void structural(X<&a_values[1]>) {}
void structural(X<&a_values[2]>) {}
void structural(X<1.5>) {}
void structural(X<2.5>) {}

struct Conv {
    int v;
    operator auto() const { return v; }
    operator auto*() { return &v; }
};
int conv(const Conv &c) { int i = c; return i; }
int *convp(Conv &c) { int *i = c; return i; }

extern "C" int closure() {
    auto l = [](int x) { return x; };
    return l(1);
}

int redeclared() {
    struct N;
    using T = N *;
    struct N { int s; };
    N o{1};
    T p = &o;
    return p->s;
}
