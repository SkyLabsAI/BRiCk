template <typename T> struct Base {
    T x;
};
template <typename T> struct Derived : Base<T> {
    T y;
};

template <typename T> T helper() { return T{7}; }
template <typename T> inline T var = helper<T>();

constexpr int in_class() { return 3; }
struct Constants {
    static const int value = in_class();
};
