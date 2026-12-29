// The size of &C::x comes from the type that BRiCk gives to this expression.
struct C {
    int data;
    void function() const;
    static void static_function();
    // C++23: &C::explicit_object is an ordinary pointer to a function.
    void explicit_object(this C &);
    // cpp2v does not support __unaligned.
    using Fn = void();
    using UnalignedFn = __unaligned Fn;
    UnalignedFn unaligned_function;
};

unsigned long data() { return sizeof(&C::data); }
unsigned long function() { return sizeof(&C::function); }
unsigned long static_function() { return sizeof(&C::static_function); }
unsigned long explicit_object() { return sizeof(&C::explicit_object); }
unsigned long unaligned_function() { return sizeof(&C::unaligned_function); }

static_assert(sizeof(&C::data) == 8 && sizeof(&C::function) == 16);
static_assert(sizeof(&C::static_function) == 8 && sizeof(&C::explicit_object) == 8);
static_assert(sizeof(&C::unaligned_function) == 16);
