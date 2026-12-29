// cpp2v does not support __unaligned. The size of a pointer to a member depends
// on the member type, so the two pointers to member functions have no size.
struct C {
    int m;
};
using Fn = void();
using UnalignedFn = __unaligned Fn;

struct Function { __unaligned Fn C::*x; };
struct FunctionAlias { UnalignedFn C::*x; };
struct Data { __unaligned int C::*x; };
static_assert(sizeof(Function) == 16 && sizeof(FunctionAlias) == 16 && sizeof(Data) == 8);
