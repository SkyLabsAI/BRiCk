// The implicit copy constructor is deprecated ([depr.impldec]), because the
// class declares a copy assignment operator.
struct Trivial {
    int n;
    Trivial &operator=(const Trivial &) = default;
};
Trivial make() { return {1}; }
