// The functions `bad_*` have a lambda that GCC 14 and 15 compile to wrong code
// (SkyLabsAI/BRiCk#861): the body reads the capture from a wrong address. The
// functions `good_*` are correct with GCC too. `wide_no_read` is also correct with
// GCC, but it is refused. Clang is right for all of them.

struct Copy {
    int a = 3;
    Copy() {}
    Copy(const Copy &o) : a(o.a) {}
};
struct Move {
    int a = 3;
    Move() {}
    Move(const Move &) = default;
    Move(Move &&o) : a(o.a) {}
};
struct Dtor {
    int a = 3;
    ~Dtor() {}
};
struct Trivial {
    int a = 3;
};
struct NoCopy {
    int a = 3;
    NoCopy() {}
    NoCopy(const NoCopy &) = delete;
};
// The copy constructor is not trivial, and the move constructor is trivial.
struct OnlyCopy {
    int a = 3;
    OnlyCopy() {}
    OnlyCopy(const OnlyCopy &o) : a(o.a) {}
    OnlyCopy(OnlyCopy &&) = default;
};
struct OnlyMove {
    int a = 3;
    OnlyMove() {}
    OnlyMove(OnlyMove &&) = default;
};

int bad_copy(int k) {
    Copy b;
    return [b, k](this auto self) { return k; }();
}
int bad_move(int k) {
    Move b;
    return [b, k](this auto self) { return k; }();
}
int bad_dtor(int k) {
    Dtor b;
    return [b, k](this auto self) { return k; }();
}
int bad_const(int k) {
    Copy b;
    return [b, k](this const auto self) { return k; }();
}
int bad_unnamed(int k) {
    Copy b;
    return [b, k](this auto) { return k; }();
}
int bad_ref(int k) {
    Copy b;
    return [b, &k](this auto self) { return k; }();
}
int bad_init(int k) {
    return [b = Copy(), j = k](this auto self) { return j; }();
}
int bad_nested(int k) {
    Copy b;
    return [b, k](this auto self) { return [&] { return k; }(); }();
}
// The closure has no copy constructor, and its move constructor is trivial. So
// [class.temporary]/3 permits a temporary copy, but GCC does not make one.
int bad_mixed(int k) {
    return [a = OnlyCopy(), b = OnlyMove(), k](this auto self) { return k; }();
}

// cpp2v marks each instance of a template, and decides for each one.
template <class T> int bad_template(int k) {
    T b;
    return [b, k](this auto self) { return k; }();
}
template <class T> int good_template(int k) {
    T b;
    return [b, k](this auto self) { return k; }();
}
int templates(int k) { return bad_template<Copy>(k) + good_template<Trivial>(k); }

// Only the class of the object counts, and not the closure type.
template <class L, class B> struct derived : L {
    B b;
    using L::operator();
    derived(L l) : L(l) {}
};
int bad_derived(int k) {
    auto l = [k](this auto self) { return k; };
    derived<decltype(l), Copy> d(l);
    return d();
}
int good_derived(int k) {
    auto l = [k](this auto self) { return k; };
    derived<decltype(l), Trivial> d(l);
    return d();
}

int good_trivial(int k) {
    Trivial b;
    return [b, k](this auto self) { return k; }();
}
int good_large(int k) {
    struct { int a[20]; } b{};
    return [b, k](this auto self) { return k; }();
}
int good_lvalue_ref(int k) {
    Copy b;
    return [b, k](this auto const &self) { return k; }();
}
int good_rvalue_ref(int k) {
    Dtor b;
    return [b, k](this auto &&self) { return k; }();
}
int good_implicit(int k) {
    Copy b;
    return [b, k] { return k; }();
}
int good_no_copy(int k) {
    return [b = NoCopy(), k](this auto self) { return k; }();
}
int good_no_capture(int k) {
    return [](this auto self, int j) { return j; }(k);
}
struct Member {
    Copy b;
    int m = 3;
    int good_member(this Member self) { return self.m; }
    int good_captured_object(this Member self) {
        return [self] { return self.m; }();
    }
};
int good_members() {
    Member a;
    return a.good_member() + a.good_captured_object() - 3;
}

int wide_no_read(int k) {
    Copy b;
    return [b](this auto self, int j) { return j; }(k);
}
