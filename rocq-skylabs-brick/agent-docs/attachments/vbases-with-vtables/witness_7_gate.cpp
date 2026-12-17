extern "C" int puts(const char *);
extern "C" int fflush(void *);
struct I { virtual int f() { return 0; } };   // nearly empty: only a vptr
struct L;
L* g_l;
I* g_i;
struct L : virtual I { long l; L() : l(3) { g_l = this; } };
struct C : virtual I { int x; int f() override { return 1; } C() : x(4) { g_i = g_l; } };   // L is fully constructed here
struct G : L, C { };   // I is at offset 0 and shares L's vptr
void test() {
  G g;
  I* now = static_cast<L*>(&g);
  if (g_i == now) { for (;;) {} }
}
int main() { puts("ENTERED_TEST"); fflush(0); test(); puts("REACHED_END_OF_TEST"); return 0; }
