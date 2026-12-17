// Gstruct only: B1's vptr still holds C's vtable while B2's destructor runs.
extern "C" int puts(const char *);
extern "C" int fflush(void *);
struct B1 { virtual int f() { return 1; } };
B1* g_b1; int seen;
struct B2 { int y = 0; ~B2() { seen = g_b1->f(); } };
struct C : B1, B2 { int f() override { return 2; } };
void test() { { C c; g_b1 = &c; } if (seen == 1) { for (;;) {} } }
int main() { puts("ENTERED_TEST"); fflush(0); test(); puts("REACHED_END_OF_TEST"); return 0; }
