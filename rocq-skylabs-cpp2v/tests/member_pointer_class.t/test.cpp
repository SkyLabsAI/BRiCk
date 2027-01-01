struct B {
    int x;
    int f();
};
struct D : B {};
struct E : D {};
typedef const B CB;
typedef B AB;
using AD = D;

// The type of each member is `int B::*`.
struct Data {
    int B::*plain;
    decltype(&D::x) inherited;
    decltype(&E::x) inherited2;
    decltype(&AD::x) inherited_alias;
    int AB::*alias;
    int CB::*const_alias;
    int __attribute__((aligned(4))) AB::*aligned;
};

// The type of each member is `int (B::*)()`.
struct Function {
    int (B::*plain)();
    decltype(&D::f) inherited;
    int (CB::*const_alias)();
};

// The program names the class `D`: the type of each member is `int D::*`.
struct Derived {
    int D::*plain;
    int AD::*alias;
};

struct Incomplete;
struct Forward {
    int Incomplete::*plain;
};

// The types of these variables come from their initializers.
auto pm = &D::x;
auto pf = &D::f;
auto ppm = &pm;

// A local class with an earlier declaration. Its name is that of its definition,
// also in the types of `p`, which is declared before the definition, and `q`.
int local() {
    struct N;
    int N::*p = nullptr;
    struct N {
        int s;
    };
    int N::*q = &N::s;
    return p == q;
}

template <typename T>
struct Tpl {
    int m;
    int T::*param;
    int Tpl::*self;
    int Tpl<T *>::*other;
    int CB::*const_alias;
    decltype(&D::x) inherited;
};
struct Instance {
    decltype(&Tpl<B>::m) p;
    int Tpl<AB>::*q;
};
template struct Tpl<B>;
