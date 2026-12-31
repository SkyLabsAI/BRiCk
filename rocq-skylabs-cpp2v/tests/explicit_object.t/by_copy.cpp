// The closure holds a copy of the object. Clang 21 keeps the body of this lambda
// dependent after it instantiates it: the return type stays `auto`, and the code
// generator crashes. Clang 22 corrects this.
#if __clang_major__ < 22
int clang_too_old;
#else
struct S {
    int m = 3;
    int by_copy() {
        auto f = [*this](this auto &&self) { return m; };
        return f();
    }
};
#endif
