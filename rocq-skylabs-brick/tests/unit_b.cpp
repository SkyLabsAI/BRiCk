#include "unit.hpp"

const int k = 2;
static int s(int x) {
    static int v = 0;
    return x + v + 2;
}
namespace {
int g() { return s(k) + 2; }
}
int b() { return g(); }
