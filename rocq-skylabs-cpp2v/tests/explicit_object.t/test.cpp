// Member functions with an explicit object parameter (C++23).
struct C {
    int d = 1;

    // The kinds of object parameters, and default arguments.
    int by_ref(this C &self, int x) { return self.d + x; }
    int by_const_ref(this C const &self) { return self.d; }
    int by_rvalue_ref(this C &&self) { return self.d; }
    int by_value(this C self, int x = 5) { return self.d + x; }
    int unnamed(this C const &) { return 0; }
    int converted(this int n) { return n; }

    // Operators and conversion functions.
    int operator+(this C const &self, int x) { return self.d + x; }
    int operator()(this C self, int x, int y = 2) { return self.d + x + y; }
    int operator[](this C const &self, int x) { return self.d + x; }
    int operator-(this C const &self) { return -self.d; }
    C *operator->(this C &self) { return &self; }
    C &operator=(this C &self, int x) { self.d = x; return self; }
    C &operator=(this C &self, C const &) = default;
    bool operator==(this C const &, C const &) = default;
    operator int(this C const &self) { return self.d; }
    operator long(this C self) { return self.d; }

    // Overloads with and without <<this>>.
    int two(int x) { return x; }
    int two(this C const &self) { return self.d; }
    bool one(C) { return false; }
    bool one(this C) { return true; }
    static bool other(C) { return false; }
    bool other(this C) { return true; }
    operator char(this C &) { return 'a'; }
    operator char(this C const &) { return 'b'; }

    // Templates.
    template <class Self> int &member(this Self &self) { return self.d; }
};

struct D : C {
    int e = 2;
};

int calls(C &c, C const &k, D &d, C *p) {
    c = 3;
    c = k;
    return c.by_ref(42) + c.by_const_ref() + C{}.by_rvalue_ref() +
           c.by_value() + p->unnamed() + c.converted() + d.by_ref(1) + (c + 1) +
           c(1) + c[2] + -c + c->d + (c == k) + (int)c + (int)(long)k +
           c.two(1) + c.two() + c.one(c) + c.one() + (char)c + (char)k +
           c.member() + d.member();
}

// The captures of a lambda with an explicit object parameter are members of
// that parameter.
struct S {
    int m = 3;
    int captures() {
        int x = 1, y = 2;
        auto by_value = [x, &y](this auto self, int n) { return x + y + n; };
        auto recursive = [x](this auto const &self, int n) -> int {
            return n == 0 ? x : self(n - 1);
        };
        auto unnamed = [x](this auto const &) { return x; };
        auto by_pointer = [this](this auto &&self) { return m; };
        auto nested = [x](this auto &self) {
            return [&x](this auto) { return x; }();
        };
        return by_value(1) + recursive(2) + unnamed() + by_pointer() +
               nested();
    }
};

// A declaration in the body can hide the object parameter: this gives 2.
int hidden() {
    int x = 1;
    auto a = [x](this auto &self, auto &other) -> int {
        x = 2;
        {
            auto &self = other;
            return x;
        }
    };
    auto b = a;
    return a(b);
}

// The hidden variable of the structured binding is not the object parameter.
int binding() {
    struct P { int u, v; };
    int x = 1;
    auto l = [x](this auto const &) {
        auto [u, v] = P{x, 2};
        return u + v + x;
    };
    return l();
}

// The object can have a class derived from the closure type.
template <class... Ts> struct overload : Ts... {
    using Ts::operator()...;
};
template <class... Ts> overload(Ts...) -> overload<Ts...>;

int derived() {
    int k = 7;
    overload o{[k](this auto self, int) { return k; },
               [&k](this auto const &self, long) { return k; }};
    return o(1) + o(1l);
}

struct Empty {};
template <class L> struct indirect : Empty, virtual L {
    indirect(L l) : L(l) {}
};

int virtual_base() {
    int k = 7;
    indirect o{[k](this auto const &self) { return k; }};
    return o();
}

// `return x;` can elide the constructor also if `x` converts through a
// conversion function with an explicit object parameter: GCC elides it in
// `deduced`, where Clang does not.
namespace elide {
struct Ref {
    int *c;
};
struct X {
    int *c;
    X(int *p) : c(p) {}
    X(X &o) : c(o.c) {}
    X(Ref r) : c(r.c) { ++*r.c; }
    operator Ref(this X &&s) { return {s.c}; }
};
X named(int *p) {
    X x(p);
    return x;
}
template <typename Q> auto deduced(Q, int *p) {
    X x(p);
    return x;
}
X use(int *p) { return deduced(0, p); }
X spelled(int *p) { // not eligible
    X x(p);
    return static_cast<X &&>(x).operator Ref();
}
} // namespace elide
