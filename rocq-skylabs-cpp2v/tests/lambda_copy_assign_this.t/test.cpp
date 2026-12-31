// In the assignment operators of a closure type, `this` is the closure
// (https://eel.is/c++draft/expr.prim.lambda.closure#17).
template <class F> int assign(F f) {
  F g(f);
  g = f;
  g = static_cast<F &&>(f);
  return g(1);
}
int no_capture() { return assign([](int x) { return x; }); }
