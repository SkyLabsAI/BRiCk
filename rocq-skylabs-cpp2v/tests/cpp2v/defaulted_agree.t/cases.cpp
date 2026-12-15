// The cases of <<rocq-skylabs-brick/tests/defaulted_copy_ctor.v>>.
int g;
enum E { e0, e1 };
union U { int i; char c; };
struct M { int m; };
struct B {
  int b;
  B() = default;
  B(const B&) = default;
  B(B&&) = default;
};
struct V { virtual void f() {} int v; };
struct X : B, V {
  int i;
  const int c = 0;
  mutable int u;
  E e;
  int* p;
  int M::* mp;
  int& r = g;
  M mm;
  U un;
};

struct AU { union { int x; char y; }; int z; };  // anonymous union member

struct NP { decltype(nullptr) np; int k; };      // [Cnull2ptr], not [Cl2r]

struct N { N() = default; N(N&) = default; };
struct T { N n; int k; };                   // T::T(T&), no T::T(T&&)


// Unsupported
struct A { int a[2]; };                     // array member
struct CM { const M cm; };                  // move: M(const M&&) is not declared
struct CO { int x; CO() = default; CO(const CO&) = default; ~CO() {} };
struct MC { CO co; };                       // move: CO has no move constructor
struct MU { mutable M m; };                 // copy: M(M&) is not declared
struct VC { VC() = default; VC(const volatile VC&) {} };
struct VM { volatile VC m; };               // volatile class member
// Constructors with unsatisfied constraints are not viable, and cpp2v
// does not print them: the copy of [C<char>] calls the template, and the
// move of [C3<char>] calls the copy constructor.
template <class Z> struct C {
  C();
  C(const C&) requires (sizeof(Z) > 4);
  template <class U> C(const U&);
};
struct XC { C<char> c; };
struct YC : C<char> {};
template <class Z> struct C3 { C3(); C3(C3&&) requires (sizeof(Z) > 4); C3(const C3&); };
struct XC3 { C3<char> c; };
// Two copy constructors that differ only by their constraints share one
// name. C++ calls the more constrained one, so cpp2v gives the name no
// body (it does not use the [Defaulted] one).
template <class Z> struct Q {
  Z z;
  Q() = default;
  Q(const Q&) = default;
  Q(const Q&) requires (sizeof(Z) <= 4);
};
struct HQ { Q<int> q; };
inline void copy_q(Q<int>& a) { Q<int> b(a); }
// Checking these constraints is an error, so no program can call these
// members. cpp2v drops them and reports no error.
template <class Z> struct Bad { static_assert(sizeof(Z) == 0); static constexpr bool value = true; };
constexpr bool nonconst();
template <class Z> struct SE {
  void he() requires Bad<Z>::value;
  void nc() requires (Z{} == 0 && nonconst());
  void nb() requires (Z{});
};
inline SE<char> se;
// Destructors that differ only by their constraints: no body.
template <class Z> struct DQ { ~DQ() = default; ~DQ() requires (sizeof(Z) > 0); };
static_assert(sizeof(DQ<int>) > 0);
// The constraint of the twin cannot be checked here ([W::X] is
// incomplete), but other translation units can check it. So the
// [Defaulted] constructor gets no body in every translation unit.
struct W { struct X; };
template <class Z> struct QW {
  QW() = default;
  QW(const QW&) = default;
  QW(const QW&) requires (sizeof(typename Z::X) > 0);
};
static_assert(sizeof(QW<W>) > 0);
// Top-level [const] on a parameter is not part of the name, so these two
// [f] are twins. C++ calls the more constrained one, which has no body.
template <class Z> concept SC = sizeof(Z) > 0;
template <class Z> concept BC = SC<Z> && (sizeof(Z) > 1);
template <class Z> struct A3 {
  int f(int) requires BC<Z>;
  int f(const int x) requires SC<Z> { return x + 1; }
};
template struct A3<int>;
// The name of [B2(const B2&, ...)] is [B2::B2(const B2&)]. It is the copy
// constructor of [B2], and the copy of [X2] calls it. [B2] has no move
// constructor, so the move of [X2] also calls it: unsupported.
struct B2 { int b; B2() = default; B2(const B2&, ...) {} };
struct X2 { B2 b; };
struct EX { int e; EX() = default; explicit EX(const EX&) = default; };
struct XE { EX ex; };                       // explicit copy constructor; move: EX has no move constructor
struct NU { [[no_unique_address]] M m; int k; };
// Unsupported
struct LD { long double d; };               // BRiCk does not support long double
struct KC { int k; KC() = default; KC(const KC&) {} };
struct KX { KC kc; KX() = default; KX(KX&) = default; }; // KC(KC&) is not declared

namespace more {
// Scalar types that BRiCk supports.
struct SC {
  enum class EC { a } ec;
  bool b; char c; signed char sc; unsigned char uc; wchar_t w;
  char8_t c8; char16_t c16; char32_t c32;
  short s; unsigned short us; unsigned u; long l; unsigned long ul;
  long long ll; unsigned long long ull; __int128 i128; unsigned __int128 u128;
  float f; double d; __float128 f128; _Float16 f16;
  void (*fp)(); void (SC::*mfp)(); const int* const cp = nullptr;
  volatile int vi;
  void (&fr)(); const int& cr = g;
};
// Members whose type is an alias.
typedef int int_alias;
using M_alias = M;
struct AL { int_alias i; const M_alias cm; M_alias m; };
// An aligned typedef that does not change the alignment prints as its
// underlying type.
typedef int same_int __attribute__((aligned(4)));
struct SA { same_int x; };
// A parameter type that is an alias of the class.
struct TP;
typedef TP TP_alias;
struct TP { int x; TP() = default; TP(const TP_alias&) = default; TP(TP_alias&&) = default; };

// Types that [defaulted_copy.inits] does not support, because of the term
// that cpp2v prints for them. cpp2v keeps the bodies of clang.
struct __attribute__((packed)) PK { char c; int i; };   // [Trealigned] member
struct PKB : M { PK pk; };                               // but not here
struct RR { int&& r; };                                  // [Trv_ref] member
struct CX { _Complex double z; };                        // [Tunsupported]
struct BI { _BitInt(12) b; };                            // [Tunsupported]
struct BF { int b : 3; int k; };                         // a bit-field: [Gopaque]
struct HB { BF bf; int k; };
typedef int over_int __attribute__((aligned(16)));
struct OA { over_int x; };                               // [Trealigned] member
typedef int ma_int __attribute__((may_alias));
struct MA { ma_int x; };                                 // [Tattributed] member
struct AP;
typedef AP AP_attr __attribute__((may_alias));
struct AP { int x; AP() = default; AP(const AP_attr&) = default; }; // [Tattributed] parameter
struct HAP { AP ap; };
struct VB { int v; };
struct VD : virtual VB { int d; };                       // virtual base
struct HVD { VD vd; };
}
