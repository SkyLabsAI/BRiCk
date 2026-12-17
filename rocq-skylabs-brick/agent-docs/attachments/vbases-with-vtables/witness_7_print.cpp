#include <cstdio>
struct I { virtual int f() { return 0; } };
struct L;
L* g_l;
long seen = -1;
struct L : virtual I { long l = 3; L() { g_l = this; } };
struct C : virtual I {
  int x = 4;
  int f() override { return 1; }
  C() { I* i = g_l; seen = (char*)i - (char*)g_l; }   // L is fully constructed here
};
struct G2 : L, C { };
int main() {
  setvbuf(stdout, nullptr, _IONBF, 0);
  G2 g;
  I* now = static_cast<L*>(&g);
  printf("cast during C ctor: I - L = %ld; after: %ld\n", seen, (long)((char*)now - (char*)static_cast<L*>(&g)));
  return 0;
}
