#include <cstdio>
struct B1;
B1* g_b; int seen = -1;
int call(B1* b);
struct M { ~M() { seen = call(g_b); } };
struct B1 { M m; virtual int f() { return 1; } ~B1() {} };          // empty body; member with nontrivial dtor
struct C : B1 { int f() override { return 2; } };
int call(B1* b) { return b->f(); }
struct V { virtual int f() { return 1; } long v = 0; };
struct L : virtual V { M m; ~L() {} };
struct G : L { int f() override { return 2; } };
int main() {
  { C c; g_b = &c; } printf("Gstruct: seen=%d (B1::f=1 per [class.cdtor]/4)\n", seen);
  return 0;
}
