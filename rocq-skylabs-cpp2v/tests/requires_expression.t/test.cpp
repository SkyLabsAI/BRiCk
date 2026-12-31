// Clang computes the value of a requires-expression that is not dependent.

struct F { void foo(); };

bool satisfied() { return requires(F f) { f.foo(); }; }
template <class T> bool simple() { return requires(T t) { t.foo(); }; }
template <class T> int branch() {
  if constexpr (requires(T t) { t.foo(); }) return 1;
  else return 2;
}
int instances() { return simple<F>() + simple<int>() + branch<F>() + branch<int>(); }
