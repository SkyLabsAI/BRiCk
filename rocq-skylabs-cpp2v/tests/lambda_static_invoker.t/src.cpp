// The conversion of a lambda without captures to a function pointer returns
// a pointer to the static invoker of the closure type (if the call operator
// is not static), which calls the
// function call operator on a default-constructed closure object
// (https://eel.is/c++draft/expr.prim.lambda.closure#11). Clang's AST gives
// the invoker an empty body.

struct S { int x; };

// Parameters that the invoker forwards: scalars and references.
int scalar() { int (*f)(int) = [](int n) { return n + 1; }; return f(9); }
int ref() { void (*f)(int&) = [](int& n) { n += 4; }; int k = 3; f(k); return k; }
int rref() { int (*f)(int&&) = [](int&& n) { return n; }; return f(5); }
int two() { int (*f)(int, const S&) = [](int a, const S& b) { return a + b.x; }; return f(1, S{2}); }
int unnamed() { int (*f)(int*) = [](int*) { return 1; }; return f(nullptr); }
int& ret_ref(int& r) { int& (*f)(int&) = [](int& n) -> int& { return n; }; return f(r); }
int is_noexcept() { int (*f)(int) noexcept = [](int n) noexcept { return n; }; return f(1); }
int is_mutable() { int (*f)(int) = [](int n) mutable { return n; }; return f(1); }

// A generic lambda: each invoker calls the specialization of the call
// operator template with its own template arguments.
int generic() {
    auto c = [](auto n) -> int { return int(sizeof(n)) + int(n); };
    int (*f)(int) = c;
    int (*g)(long) = c;
    return f(3) + g(3);
}

// A direct call and a call through the invoker reach the same call operator,
// and so the same static local variable.
int state() {
    auto c = [](int n) { static int count = 0; count += n; return count; };
    int (*f)(int) = c;
    return 10 * c(4) + f(3);
}

// The conversion is not used: the invoker is only declared.
int unused() { return [](int n) { return n; }(1); }

// Invokers that cpp2v does not print as a call: the body is unsupported.
int class_param() { int (*f)(S) = [](S s) { return s.x; }; return f(S{1}); }
S class_result() { S (*f)(int) = [](int n) { return S{n}; }; return f(1); }
using function = int(int);
int (*function_rref())(function&&) { return [](function&& h) { return h(1); }; }
int variadic() { int (*f)(int, ...) = [](int n, ...) { return n; }; return f(1, 2); }
