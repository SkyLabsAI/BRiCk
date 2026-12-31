#include <vector>
struct N { int x; };
void g() { std::vector<N> v; v.push_back(N{}); }
