#include "inc.hpp"

Config View::conf{1};
const int View::n;
#if __cplusplus < 201703L
constexpr int View::ce;
#endif
int cx = 1;
template <> int S2<int>::x = 7;

template <> auto twice<int>(int x) { return x * 2; }
auto later() { return 1; }

unsigned long npos() { return S<int>::npos; }

int use(const Holder &h) {
  int i = h.b;
  return h.b.get() + h.b.ref() + i + peek(h.b) + twice(2) + vt<int> + later() +
         View::ce;
}
