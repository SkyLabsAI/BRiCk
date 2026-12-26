// A capture of `this` stores a pointer to the object in the closure. A
// by-copy capture of `*this` stores a copy of the object, and `this` in the
// body is the address of the copy.
struct S {
    int x;
    int by_pointer() {
        auto c = [this](int d) { return x + d; };
        return c(1);
    }
    int by_default_reference() {
        auto c = [&]() { return x; };
        return c();
    }
    int by_copy() {
        auto c = [*this]() { return x; };
        return c();
    }
    int by_copy_mutable() {
        auto c = [*this]() mutable { x = 1; return x; };
        return c();
    }
    int by_copy_const() const {
        auto c = [*this]() { return x; };
        return c();
    }
    int nested() {
        auto c = [*this]() {
            auto d = [this]() { return x; };
            return d();
        };
        return c();
    }
    int generic() {
        auto c = [*this](auto y) { return this->x + y; };
        return c(1);
    }
};
