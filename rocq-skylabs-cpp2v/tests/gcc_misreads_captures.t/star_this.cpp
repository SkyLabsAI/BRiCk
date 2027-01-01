// The closure holds a copy of the object. Clang 21 keeps the body of this lambda
// dependent after it instantiates it, so the type checker rejects it. Clang 22
// corrects this.
struct Copy {
    int a = 3;
    Copy() {}
    Copy(const Copy &o) : a(o.a) {}
};
struct Outer {
    Copy b;
    int m = 3;
    int bad_star_this() {
        return [*this](this auto self) { return m; }();
    }
};
