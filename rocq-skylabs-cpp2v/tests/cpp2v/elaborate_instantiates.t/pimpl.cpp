template <class T> struct D {
  void operator()(T *p) const { static_assert(sizeof(T) > 0, "incomplete"); delete p; }
};
template <class T> struct UP {
  T *p;
  UP() : p(nullptr) {}
  ~UP() { D<T>()(p); }
};
struct Impl;
struct X { UP<Impl> p; };
struct Impl { ~Impl(); };
void f() { X x; }
