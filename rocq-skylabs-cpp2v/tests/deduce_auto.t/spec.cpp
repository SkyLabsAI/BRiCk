#include "spec.hpp"

template <> inline auto Box2<int>::get() const { return 42L; }
long use2(const Holder2 &h) { return h.b.get(); }
