template <class T> struct W {
  W() = default;
  W(const W &) { T a = -1; unsigned b = 0; (void)(a < b); }
};
struct X { W<int> w; };
X make() { return X{}; }
void g(const X &a) { X b(a); }
