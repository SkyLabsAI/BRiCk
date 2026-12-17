// [class.cdtor]/4 example, instrumented: what does a->f() call during B's ctor?
#include <cstdio>
struct V { virtual int f() { return 0; } virtual int g() { return 0; } };
struct A : virtual V { int f() override { return 1; } };
struct B : virtual V { int g() override { return 2; } B(V*, A*); };
struct D : A, B { int f() override { return 3; } int g() override { return 4; } D() : B((A*)this, this) { } };
B::B(V* v, A* a) { printf("f()=%d g()=%d v->g()=%d a->f()=%d\n", f(), g(), v->g(), a->f()); }
int main() { D d; return 0; }
