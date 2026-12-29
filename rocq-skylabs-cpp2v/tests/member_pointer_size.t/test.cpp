struct C {
    int m;
};
struct Incomplete;
struct Base {
    int b;
    virtual void f();
};
struct Virtual : virtual Base {
    void f() override;
};
using Fn = void();
typedef __attribute__((noreturn)) void NoReturn();
typedef int A32 __attribute__((aligned(32)));

// Pointers to data members. Each class has one member, so that its size is the
// size of the member.
struct Data { int C::*x; };
struct DataConst { const int C::*const x = nullptr; };
struct DataArray { int (C::*x)[3]; };
struct DataPointer { void (*C::*x)(); };
struct DataNested { int C::*C::*x; };
struct DataNestedFn { void (C::*C::*x)(); };
struct DataAligned { A32 C::*x; };
struct DataIncomplete { int Incomplete::*x; };
struct DataVirtual { int Virtual::*x; };
struct DataDecltype { decltype(&C::m) x; };
struct DataTransform { __remove_pointer(int *) C::*x; };
// cpp2v does not support the types of these two members.
struct DataLongDouble { long double C::*x; };
struct DataVector { int __attribute__((vector_size(16))) C::*x; };

// Pointers to member functions.
struct Function { void (C::*x)(); };
struct FunctionConst { void (C::*x)() const; };
struct FunctionRef { int (C::*x)(int) &&; };
struct FunctionNoexcept { void (C::*x)() noexcept; };
struct FunctionVariadic { int (C::*x)(int, ...); };
struct FunctionAlias { Fn C::*x; };
struct FunctionAttribute { NoReturn C::*x; };
struct FunctionIncomplete { Fn Incomplete::*x; };
struct FunctionVirtual { void (Virtual::*x)(); };
struct FunctionDecltype { decltype(&Base::f) x; };
struct FunctionTypeof { __typeof__(void()) C::*x; };
struct FunctionTransform { __remove_pointer(void (*)()) C::*x; };
struct FunctionLongDouble { long double (C::*x)(long double); };

template <typename T>
struct Member { T C::*x; };
template struct Member<int>;
template struct Member<Fn>;

constexpr unsigned long word = sizeof(__PTRDIFF_TYPE__);
static_assert(sizeof(int C::*) == word && alignof(int C::*) == word);
static_assert(sizeof(Fn C::*) == 2 * word && alignof(Fn C::*) == word);
static_assert(sizeof(Member<int>) == word && sizeof(Member<Fn>) == 2 * word);
