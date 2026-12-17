// Gstruct only, no conversions: clang writes C's vptrs before B2's initializer because it mentions `this`.
extern "C" int puts(const char *);
extern "C" int fflush(void *);
struct B1;
B1* g_b1;
struct B1 { B1() { g_b1 = this; } virtual int f() { return 1; } };
struct B2 { int x; B2(int v, const void*) : x(v) {} };
struct C : B1, B2 { int f() override { return 2; } C() : B2(g_b1->f(), this) {} };
void test() { C c; if (c.x == 1) { for (;;) {} } }
int main() { puts("ENTERED_TEST"); fflush(0); test(); puts("REACHED_END_OF_TEST"); return 0; }
