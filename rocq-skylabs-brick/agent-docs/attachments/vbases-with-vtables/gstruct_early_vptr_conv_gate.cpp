// Gstruct only: clang installs C's vptrs before a base initializer that mentions `this`.
extern "C" int puts(const char *);
extern "C" int fflush(void *);
struct B1 { virtual int f() { return 1; } };
struct B2 { int x; B2(int v) : x(v) {} };
struct C;
int probe(C* c);
struct C : B1, B2 { int f() override { return 2; } C() : B2(probe(this)) {} };
int probe(C* c) { B1* b = c; return b->f(); }
void test() { C c; if (c.x == 1) { for (;;) {} } }
int main() { puts("ENTERED_TEST"); fflush(0); test(); puts("REACHED_END_OF_TEST"); return 0; }
