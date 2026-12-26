// The four bindings name the results of calls of [get], which are prvalues.
namespace std {
using size_t = decltype(sizeof(0));
template <class T> struct tuple_size;
template <size_t I, class T> struct tuple_element;
template <size_t I, class T> struct tuple_element<I, const T> { using type = const typename tuple_element<I, T>::type; };
}
struct Tup { int v; template <std::size_t I> int get() const { return v; } };
namespace std {
template <> struct tuple_size<Tup> { static constexpr size_t value = 2; };
template <> struct tuple_size<const Tup> { static constexpr size_t value = 2; };
template <size_t I> struct tuple_element<I, Tup> { using type = int; };
}
void bindings() {
    const auto &[a, b] = Tup{3};
    auto &&[c, d] = Tup{4};
}
