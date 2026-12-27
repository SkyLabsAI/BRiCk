// A record with a non-empty base. Kept apart from test.cpp because the
// type checker run by --check-types does not support the derived-to-base
// casts in its implicit members.

struct B {
    int a : 3;
};

struct D : B {
    int f : 3;  // run "f": supported, a base's bit-fields are not adjacent
    int sep;
    int g : 2;  // run "g": supported
};
