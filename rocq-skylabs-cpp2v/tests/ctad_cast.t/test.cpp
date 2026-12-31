// Functional casts to a placeholder (https://eel.is/c++draft/expr.type.conv#1).

template <class T> struct Box { T v; Box(T v) : v(v) {} };
template <class T> struct Agg { T a; T b; };
template <class T> Agg(T, T) -> Agg<T>;
template <class T> struct Pun { T v; template <class U> Pun(U u) : v(u) {} };
template <class U> Pun(U) -> Pun<long>;
struct Out { template <class T> struct In { T v; In(T v) : v(v) {} }; };

int paren(int x) { return Box(x).v; }
int brace(int x) { return Box{x}.v; }
int aggregate(int x) { return Agg{x, 2}.b; }
long guide(int x) { return Pun(x).v; }
int nested(int x) { return Box(Agg{x, x}).v.a; }
int member(int x) { return Out::In(x).v; }
Box<int> copy(const Box<int> &b) { return Box(b); }

template <class T> int dependent(T x) { return Box(x).v; }
template <template <class> class V, class T> int parameter(T x) { return V(x).v; }
int instance(int x) { return dependent(x) + parameter<Box>(x); }

// C++20: an alias template.
template <class T> using BoxAlias = Box<T>;
int alias(int x) { return BoxAlias(x).v; }

// C++23: `auto`.
int decay_copy(const Box<int> &b) { return auto(b).v + auto{b.v}; }
