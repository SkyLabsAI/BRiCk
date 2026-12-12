#include "inc.hpp"

Config View::conf{1};
const int View::n;
#if __cplusplus < 201703L
constexpr int View::ce;
#endif
int cx = 1;
template <> int S2<int>::x = 7;

unsigned long npos() { return S<int>::npos; }

int use() { return vt<int> + View::ce; }
