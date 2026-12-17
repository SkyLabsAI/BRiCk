#include "inc.hpp"

// Using the destructors makes clang define them with empty bodies: cpp2v
// still prints them as [Some Defaulted].
void test() {
  A a;
  B b;
  T t;
}

// cpp2v does not define the members of a class that is local to a function.
// The trivial destructor of [L] still prints as [Some Defaulted]: it is
// always well-formed, and destroying [l] needs it.
int local() {
  struct L { int x; };
  L l{1};
  return l.x;
}
