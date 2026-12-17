// Gvstruct: same early install, observed through a constructed virtual base.
#include <cstdio>
struct VB { virtual int f() { return 0; } };
struct L : virtual VB { int f() override { return 1; } };
struct N { int x; N(int v) : x(v) {} };
struct G;
int probe(G* g);
struct G : L, N { int f() override { return 2; } G() : N(probe(this)) {} };
int probe(G* g) { VB* v = (L*)g; L* l = g; return v->f() * 10 + l->f(); }
int main() { G g; printf("during N init: VB->f, L->f = %d\n", g.x); return 0; }
