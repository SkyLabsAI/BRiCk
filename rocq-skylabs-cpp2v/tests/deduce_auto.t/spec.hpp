// cpp2v deduces the return type of [Box2<int>::get] from the template, but
// spec.cpp has an explicit specialization with a different return type.
template <class T> struct Box2 { T v; auto get() const { return v; } };
struct Holder2 { Box2<int> b; };
