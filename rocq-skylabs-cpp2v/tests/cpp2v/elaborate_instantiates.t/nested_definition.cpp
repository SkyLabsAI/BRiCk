template <class T> struct W {
  W() = default;
  W(const W &) { static_assert(sizeof(T) == 0, "W<T>::W(const W&) instantiated"); }
};
struct Y { W<int> w; ~Y() {} }; // the copy constructor is deprecated: not declared eagerly
struct X { Y y; };
void f(X &) {}
