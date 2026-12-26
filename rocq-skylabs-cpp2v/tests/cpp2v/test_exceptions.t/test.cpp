/*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 *
 * SPDX-License-Identifier: MIT-0
 */

// cpp2v prints `try B catch ... H` as [Stry], with its handlers, and `throw`
// as [Ethrow] or [Erethrow].
//
// Each `try` function of the first part has a reference twin without `try`.
// `test.v` checks that the try-block of the function prints as the block of
// the twin does.

// A catch-all handler.
int try_add_one(int x) {
    int y = 0;
    try {
        y = x + 1;
    } catch (...) {
        y = -1;
    }
    return y;
}

int ref_add_one(int x) {
    int y = 0;
    {
        y = x + 1;
    }
    return y;
}

// Several handlers, including ones that bind the exception.
int try_typed_handlers(int x) {
    int y = 0;
    try {
        y = x * 2;
    } catch (int e) {
        y = e;
    } catch (const char *) {
        y = -2;
    } catch (...) {
        y = -1;
    }
    return y;
}

int ref_typed_handlers(int x) {
    int y = 0;
    {
        y = x * 2;
    }
    return y;
}

// Nested `try` statements, in the try-block and in a handler.
int try_nested(int x) {
    int y = 0;
    try {
        try {
            y = x + 1;
        } catch (...) {
            y = -1;
        }
        y = y + 1;
    } catch (...) {
        try {
            y = -2;
        } catch (...) {
            y = -3;
        }
    }
    return y;
}

int ref_nested(int x) {
    int y = 0;
    {
        {
            y = x + 1;
        }
        y = y + 1;
    }
    return y;
}

// Control flow leaving the try-block.
int try_control_flow(int n) {
    int sum = 0;
    for (int i = 0; i < n; ++i) {
        try {
            if (i == 3)
                continue;
            if (i == 5)
                break;
            if (i == 7)
                return -1;
            sum += i;
        } catch (...) {
            return -2;
        }
    }
    return sum;
}

int ref_control_flow(int n) {
    int sum = 0;
    for (int i = 0; i < n; ++i) {
        {
            if (i == 3)
                continue;
            if (i == 5)
                break;
            if (i == 7)
                return -1;
            sum += i;
        }
    }
    return sum;
}

// A `throw` inside the try-block. This function is not equal to its twin:
// see `test.v`.
int try_throw(int x) {
    try {
        if (x < 0)
            throw x;
        return x;
    } catch (int e) {
        return -e;
    }
}

int ref_throw(int x) {
    {
        if (x < 0)
            throw x;
        return x;
    }
}

// A function-try-block.
int try_function_block(int x) try {
    return x + 1;
} catch (...) {
    return -1;
}

int ref_function_block(int x) {
    return x + 1;
}

// A constructor function-try-block keeps its member initializers. (Its
// handler may not use members, and rethrows when it finishes.) Destructors
// and other member functions can have one too.
struct S {
    int v;
    S(int x) try : v(x) {
        v += 1;
    } catch (...) {
    }
    S(int x, long) : v(x) {
        v += 1;
    }
    ~S() try {
        v = 0;
    } catch (...) {
    }
    int get() try {
        return v;
    } catch (...) {
        return 0;
    }
};

void use_s() {
    S a(1);
    S b(1, 2L);
    a.get();
}

// The forms of `throw`, and of the handlers.

struct E {
    int code;
    E(int c);
    E(const E &);
    E(E &&);
    ~E();
};
struct D : E {
    D();
};
struct T {
    int v;
};

// A scalar: the exception object is initialized from the value.
void throw_int(int x) { throw x; }

// A class prvalue initializes the exception object, without a copy.
void throw_prvalue() { throw E(1); }

// A local variable: Clang selects the move constructor, and the standard
// permits the elision of the move.
void throw_local() {
    E e(1);
    throw e;
}

// A parameter: moved, without permission to elide.
void throw_param(E e) { throw e; }

// A variable that is declared outside the innermost try-block: copied,
// without permission to elide.
void throw_outside_try() {
    E e(1);
    try {
        throw e;
    } catch (...) {
    }
}

// A class with a trivial move constructor.
void throw_trivial() {
    T t{1};
    throw t;
}

// The array-to-pointer conversion applies to the operand.
void throw_string() { throw "message"; }

// `throw` as an operand of the conditional operator.
int throw_cond(int x) { return x < 0 ? throw x : x; }

// Handlers that bind a reference: no initializer.
int reference_handlers() {
    try {
        throw D();
    } catch (D &d) {
        return d.code;
    } catch (const E &e) {
        return e.code;
    }
    return 0;
}

// Handlers that copy the exception object. Clang's AST has the initializer
// only if the copy constructor is not trivial; cpp2v builds the others.
int value_handlers() {
    try {
        throw D();
    } catch (E e) {
        return e.code;
    } catch (const T) {
        return 1;
    }
    return 0;
}

// A new-expression calls a deallocation function if the initialization
// throws: the usual one, or the placement one that matches.
struct P {
    P(int);
    static void *operator new(unsigned long, int);
    static void operator delete(void *, int);
};
E *new_usual() { return new E(1); }
P *new_placement() { return new (2) P(1); }

// `throw;` in a handler.
void rethrow() {
    try {
        throw 1;
    } catch (...) {
        throw;
    }
}

// The function-try-block of `main`: cpp2v adds `return 0;` after it.
int main() try {
    use_s();
} catch (...) {
}
