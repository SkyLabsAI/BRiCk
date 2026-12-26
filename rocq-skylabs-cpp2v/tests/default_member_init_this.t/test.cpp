// A default member initializer that uses `this` (`b = a` is `b = this->a`).
struct Agg {
    int a;
    int b = a;
    // An aggregate initialization in a member function: `this` in the
    // default member initializer of `b` is `x`, not the object of `f`.
    int f() {
        Agg x{7};
        return x.b;
    }
    // An explicit element keeps the `this` of `g`.
    int g() {
        Agg x{7, a};
        return x.b;
    }
};

// An aggregate initialization outside a member function.
int free_function() {
    Agg x{7};
    return x.b;
}

struct Ctor {
    int a;
    int b = a;
    // The member initializer of a constructor: `this` is the object of the
    // constructor.
    Ctor(int a) : a(a) {}
    // An aggregate initialization in the body of a constructor.
    Ctor() : a(1) {
        Agg x{7};
        b = x.b;
    }
};

// The default member initializer of `m` contains an aggregate initialization.
struct Wrap {
    Agg m = Agg{3};
    Wrap() {}
};

// A nested aggregate.
struct Outer {
    Agg in;
};
int nested() {
    Outer o{};
    return o.in.b;
}

// A lambda that captures `this`.
struct Lam {
    int a;
    int b = [this] { return a; }();
};
int lambda() {
    Lam l{4};
    return l.b;
}

// `this` in the source array of a structured binding and in the bound of an
// array type (statement expressions and variable-length arrays are GNU
// extensions).
#pragma clang diagnostic ignored "-Wvla-extension"
int sink(unsigned long);
int binding() {
    struct Binding {
        int arr[2];
        int s = ({
            auto [x, y] = this->arr;
            sink(1);
        });
    };
    Binding l{{1, 2}};
    return l.s;
}
int bound() {
    struct Bound {
        int n;
        int s = sink(sizeof(int (*)[this->n]));
    };
    Bound l{6};
    return l.s;
}

// A default member initializer without `this`.
struct Plain {
    int a;
    int b = 5;
};
int plain() {
    Plain p{1};
    return p.b;
}

// The initializer of the active member of a union: `this` is the union.
union Un {
    int i;
    const void *self = this;
};
void union_member() { Un u{}; }

// An instance of a template.
template <class T> struct Tmpl {
    T a;
    T b = a;
};
int instance() {
    Tmpl<int> x{7};
    return x.b;
}

// An initializer list in a lambda: `this` in the default member initializer is
// not that of the lambda.
struct InLambda {
    int by_this() {
        return [this] { return Agg{7}.b; }();
    }
    int by_copy() {
        return [*this] { return Agg{7}.b; }();
    }
    int no_capture() {
        return [] { return Agg{7}.b; }();
    }
};

// A local class can read the constants of the function, also if another
// function uses the initializer. `k` in `other` is a different variable.
enum class E : unsigned char { A = 3 };
struct Pair {
    int x, y;
};
auto constants() {
    const int k = 43;
    constexpr bool t = true;
    constexpr char c = -3;
    constexpr E e = E::A;
    constexpr double d = 1.5;
    constexpr Pair p = {4, 5};
    int arr[6];
    struct Local {
        int a = k;
        bool b = t;
        char ch = c;
        E en = e;
        double dbl = d;
        int x = p.x;
        unsigned long size = sizeof(arr);
    };
    return Local{};
}
int other(int k) { return decltype(constants()){}.a; }
auto constructor() {
    const int k = 44;
    struct Local {
        int a = k;
        int b;
        Local(int k) : b(k) {}
    };
    return Local{1};
}

// Not constants of the function: a variable that the initializer declares, and
// an element whose index has undefined behavior.
int own_variable() {
    struct Local {
        int a = ({
            int own = 8;
            own = own + 1;
            own;
        });
    };
    return Local{}.a;
}
#pragma clang diagnostic ignored "-Winteger-overflow"
auto undefined() {
    constexpr int arr[2] = {5, 6};
    struct Local {
        int a = arr[(2147483647 + 1) & 1];
    };
    return Local{};
}

// Default arguments can also read the constants of the function. In `inner`,
// the constant and another variable `k` are in the same function.
auto default_arguments() {
    const int k = 45;
    constexpr Pair p = {4, 46};
    constexpr int arr[2] = {5, 47};
    struct Local {
        int a;
        Local(int x = k) : a(x) {}
        static int s(int x = k) { return x; }
        static int nested(int x = s()) { return x; }
        static int member(int x = p.y) { return x; }
        static int element(int x = arr[1]) { return x; }
        static unsigned long size(unsigned long x = sizeof(arr)) { return x; }
        int operator()(int x = k) { return x; }
    };
    return Local{};
}
int use_default_arguments(int k, int p, int arr) {
    using Local = decltype(default_arguments());
    Local l;
    return Local::s() + Local::nested() + Local::member() + Local::element() +
           (int)Local::size() + l();
}
auto lambda_default_argument() {
    const int k = 48;
    return [](int x = k) { return x; };
}
int use_lambda_default_argument(int k) { return lambda_default_argument()(); }
int id(int x);
int inner() {
    const int k = 49;
    int id(int x = k);
    {
        int k = 1;
        return id();
    }
}
template <typename T> T template_inner() {
    const int k = 50;
    struct Local {
        static T s(int x = k) { return x; }
    };
    {
        int k = 1;
        return Local::s();
    }
}
template int template_inner<int>();

// Not constants of the function: an earlier parameter in an operand that is not
// evaluated, and the parameter of a lambda in the default argument.
int earlier(int a, unsigned long b = sizeof(a));
int own_parameter(int x = [](int k) { return k; }(51));
unsigned long again(int a, unsigned long b = sizeof(a));
unsigned long again(int a, unsigned long b) { return b; }
int use_own(int a, int k) {
    return earlier(1) + own_parameter() + (int)again(1);
}

// Constants whose initializer is not a literal have no value: the value can
// depend on the use (`line`) or on the compiler (`size`, if the operand has
// another type in GCC). For some literals also, Clang and GCC can have
// different values: a type that is computed, and a large integer.
constexpr int two[2] = {62, 63};
template <int N> struct Member { using type = int; };
auto computed() {
    constexpr const int *k = two;
    const int k0 = sizeof(int);
    const int &k1 = two[1];
    const decltype(k0 + 1) k2 = 64;
    const unsigned long k3 = 0xffffffffffffffff;
    const Member<1>::type k4 = 64;
    struct Local {
        int line = k[__builtin_LINE() % 2];
        int size = k0;
        int reference = k1;
        int type = k2;
        unsigned long large = k3;
        int member_type = k4;
    };
    return Local{};
}
