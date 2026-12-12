template <class F> int call(F f) { return f(); }
template <class T> struct G {
  G() = default;
  G(const G &) {
    typedef T value_type;
    value_type v{};
    (void)v;
    call([] { return 0; });
  }
};
template <class T> struct W {
  W() = default;
  W(const W &) { static_assert(sizeof(T) == 0, "W<T>::W(const W&) instantiated"); }
};
struct X { G<int> g; W<int> w; };
struct Y { G<int> g; };
