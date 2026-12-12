// Declarations of a header that src.cpp defines or uses. The translation unit
// of this header must be a [sub_module] of the translation unit of src.cpp.

// Static data members.
struct Config { int a; };
struct View {
  static Config conf;          // declared only: Extern
  static const int n = 3;      // in-class initializer, defined in src.cpp
#if __cplusplus >= 201703L
  static inline int si = 4;    // inline: a definition
#endif
  static constexpr int ce = 5; // a definition in C++17, a declaration in C++14
};

extern "C" int cx;

// BRiCk issue 656: an in-class initializer and an out-of-line definition.
template <class T> struct S { static const unsigned long npos = (unsigned long)-1; };
template <class T> const unsigned long S<T>::npos;
extern template struct S<int>;

// An explicit specialization without an initializer is a declaration.
template <class T> struct S2 { static int x; };
template <> int S2<int>::x;

// A variable template that only [sizeof] uses.
template <class T> T vt = T(1);
inline unsigned long size_vt() { return sizeof(vt<int>); }

// Functions with return types that src.cpp deduces.
template <class T> struct Box {
  T v;
  auto get() const { return v; }
  decltype(auto) ref() const { return (v); }
  operator auto() const { return v; }
  friend auto peek(const Box &b) { return b.v; }
  // Valid only for a [T] with [size()]. cpp2v instantiates them for
  // [Box<int>] to deduce their return types, the instantiation fails, and
  // cpp2v undoes it.
  auto inner() const { (void)v.size(); return 1; }
  auto outer() const { return inner(); }
  // Its instantiation deduces the return type of [get].
  auto get2() const { return get(); }
};
struct Holder { Box<int> b; };

template <class T> auto twice(T x) { return x + x; }
template <> auto twice<int>(int x);

auto later();
auto never();
