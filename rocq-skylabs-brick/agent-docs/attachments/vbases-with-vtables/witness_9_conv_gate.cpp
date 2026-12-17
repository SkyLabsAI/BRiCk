// Gvstruct, no slot sharing (VB has data): clang installs G's vtables before N's initializer.
extern "C" int puts(const char *);
extern "C" int fflush(void *);
struct VB { long v = 0; virtual int f() { return 0; } };
struct L : virtual VB { int f() override { return 1; } };
struct N { int x; N(int v) : x(v) {} };
struct G;
int probe(G* g);
struct G : L, N { int f() override { return 2; } G() : N(probe(this)) {} };
int probe(G* g) { L* l = g; VB* v = l; return v->f(); }
void test() { G g; if (g.x == 1) { for (;;) {} } }
int main() { puts("ENTERED_TEST"); fflush(0); test(); puts("REACHED_END_OF_TEST"); return 0; }
