#include "inc.hpp"

int get(Derived<int> *p) { return p->y; }
int use() { return var<int>; }

const int Constants::value;
