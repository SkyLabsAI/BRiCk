// cpp2v deduces the return types of the members of [Box<int>] that src.cpp
// does not use. The instantiations of [bad] and [rec] fail. They must not
// change the translation unit.

template <class T> struct W { T x; W() : x() {} ~W() {} auto wa() const { return x; } };
template <class T> struct P { T y = T(); };
template <class T> struct S { static T sx; };
template <class T> T S<T>::sx = T(7);
template <class T> T vt = T(1);
template <class U> auto helper(U u) { return u; }

template <class T> struct Box {
  T v;
  // Local declarations: a closure type, a local class, a local enumeration
  // and a static local variable.
  int h() const {
    auto l = [&] { return v; };
    struct L { int m() { return 1; } };
    enum E { A, B };
    static int s = 3;
    return l() + L().m() + s + A;
  }
  // Valid only for a [T] with [size()]. Its instantiation also instantiates
  // [h], [W<T>], [P<T>], [S<T>::sx], [vt<T>] and [helper<T>].
  auto bad() const {
    h(); W<T> w; P<T> p; S<T>::sx = vt<T> + helper(v); (void)v.size();
    return p;
  }
  // cpp2v deduces it after the failed instantiation of [bad], which also
  // instantiated [h].
  auto good() const { return h(); }
  // Its instantiation goes past the template depth.
  auto rec() const { return Box<Box<T>>{}.rec(); }
};
struct Holder { Box<int> b; };
