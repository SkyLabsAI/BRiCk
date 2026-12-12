struct Impl;
template <class T> struct Z {
  Z() {}
  Z(const Z &) noexcept(sizeof(T) > 0) {} // the noexcept-specifier needs a complete T
};
struct X1 { Z<Impl> z; };
struct X2 { Z<Impl> z; };
void f(X1 &, X2 &) {}
