// Gvstruct, no conversion in G: L saves its VB* after its vptrs are written.
extern "C" int puts(const char *);
extern "C" int fflush(void *);
struct VB { long v = 0; virtual int f() { return 0; } };
VB* g_vb;
struct L : virtual VB { L() { g_vb = this; } int f() override { return 1; } };
struct N { int x; N(int v, const void*) : x(v) {} };
struct G : L, N { int f() override { return 2; } G() : N(g_vb->f(), this) {} };
void test() { G g; if (g.x == 1) { for (;;) {} } }
int main() { puts("ENTERED_TEST"); fflush(0); test(); puts("REACHED_END_OF_TEST"); return 0; }
