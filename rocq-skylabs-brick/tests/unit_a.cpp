#include "unit.hpp"

const int k = 1;
static int s(int x) {
    static int v = 0;
    return x + v + 1;
}
namespace {
int g() { return s(k) + 1; }
}
int a() { return g() + h(); }
