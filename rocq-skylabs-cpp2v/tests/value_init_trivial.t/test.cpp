// Value initialization T() of a class whose default constructor is trivial
// is zero-initialization alone ([dcl.init.general]/8.1, /5). cpp2v prints the
// zero-initialization; see [trivialValueInit] in PrintExpr.cpp.

enum E { E0, E1 };
struct Z { int x; };
struct Empty {};
struct Base { int b; };
struct Der : Empty, Base { int d; };
union U { int i; char c; };
struct Mixed { bool b; char c; double d; E e; int* p; U u; };
struct Arrays { int a[3]; int m[2][2]; E es[2]; Z zs[2]; };
struct AnonUnion { union { int i; char c; }; int k; };
typedef const Base ConstBase;
struct DerConst : ConstBase { int d; };
class Priv { int hidden; public: int get() const { return hidden; } };
struct HasPriv { Priv p; int k; };
struct Dflt { int x; Dflt() = default; };

int plain() { Z v = Z(); return v.x; }
int bases() { Der v = Der(); return v.b + v.d; }
int a_union() { U v = U(); return v.i; }
int mixed() { Mixed v = Mixed(); return v.e; }
int arrays() { Arrays v = Arrays(); return v.a[0]; }
int anon_union() { AnonUnion v = AnonUnion(); return v.i; }
int const_base() { DerConst v = DerConst(); v.b = 1; return v.b; }
int a_const() { const Z v = Z(); return v.x; }
int a_new() { Z* v = new Z(); int r = v->x; delete v; return r; }
int new_array() { Z* v = new Z[2](); int r = v[1].x; delete[] v; return r; }
int temporary() { int v = Z().x; return v; }
struct Holder { Z z; Z zs[2]; Holder() : z(), zs() {} };

// An array with a bound that is not a constant, and base classes.
int new_dynamic(unsigned long n) { Z* v = new Z[n](); delete[] v; return 0; }
int new_dynamic2(unsigned long n) { auto v = new Z[n][2](); delete[] v; return 0; }
struct ExplicitBase : Z { ExplicitBase() : Z() {} };
struct ExplicitVirtualBase : virtual Z { ExplicitVirtualBase() : Z() {} };

// Other members with a zero value.
enum class Forward : unsigned;
typedef int MayAlias __attribute__((may_alias));
struct Fwd { Forward e; };
struct Floats { _Float16 h; __float128 q; };
union AnonFirst { union { int i; double d; }; int x; };
union __attribute__((packed)) PackedUnion { unsigned char c; int i; };
enum class Redecl : int;
enum class Redecl : MayAlias {};
struct HasRedecl { Redecl e; };
struct HasUnderlying { __underlying_type(E) x; };
template<class T> int in_template() { Z v = Z(); return v.x; }
int instance() { return in_template<int>(); }
int redecl_enum() { HasRedecl v = HasRedecl(); return (int)v.e; }
int underlying() { HasUnderlying v = HasUnderlying(); return v.x; }
int forward_enum() { Fwd v = Fwd(); return (unsigned)v.e; }
int floats() { Floats v = Floats(); return v.h != 0; }
int anon_first() { AnonFirst v = AnonFirst(); return v.i; }
int packed_union() { PackedUnion v = PackedUnion(); return v.c; }

// The constructor call stays where the zero-initialization has no rule ...
struct MemPtr { int Z::*mp; };
struct Bits { int a : 3; int b : 5; };
struct Vol { volatile int v; };
struct [[clang::trivial_abi]] TrivialAbi { int x; };
struct __attribute__((packed)) Packed { char c; Z z; };
struct LongDouble { long double ld; };
struct Attr { MayAlias m; };
enum class AttrEnum : MayAlias;
enum class AttrEnum : int {};
enum class AttrDef : MayAlias {};
struct HasAttrEnum { AttrEnum e; };
struct HasAttrUnderlying { __underlying_type(AttrDef) x; };
struct TypeOf { __typeof__(int) x; };
using Int2 = int[2];
union ConstArray { const Int2 a; int other; };
struct AttrArray { MayAlias m[2]; };
typedef int Under __attribute__((aligned(1)));
enum class UnderEnum : Under { one = 1 };
struct HasUnderEnum { UnderEnum e; };
struct HasUnder { Under m; };
struct HasUnderArray { Under m[2]; };
struct Placeholder { int _; int _; int x; };
struct Delegate { int x; Delegate() = default; Delegate(int) : Delegate() {} };
int member_pointer() { MemPtr v = MemPtr(); return 0; }
int bit_fields() { Bits v = Bits(); return v.a; }
int a_volatile() { Vol v = Vol(); return 0; }
int trivial_abi() { TrivialAbi v = TrivialAbi(); return 0; }
int packed_class() { Packed v = Packed(); return 0; }
int long_double() { LongDouble v = LongDouble(); return 0; }
int attributed() { Attr v = Attr(); return 0; }
int attr_enum() { HasAttrEnum v = HasAttrEnum(); return 0; }
int attr_underlying() { HasAttrUnderlying v = HasAttrUnderlying(); return 0; }
int type_of() { TypeOf v = TypeOf(); return 0; }
int const_array() { ConstArray v = ConstArray(); return 0; }
int attributed_array() { AttrArray v = AttrArray(); return 0; }
int under() { HasUnder v = HasUnder(); return 0; }
int under_array() { HasUnderArray v = HasUnderArray(); return 0; }
int placeholder() { Placeholder v = Placeholder(); return v.x; }
int under_enum() { HasUnderEnum v = HasUnderEnum(); return (int)v.e; }

// ... where the class is empty, so that there is no value to give ...
int empty() { Empty v = Empty(); return 0; }

// ... where a class is not an aggregate, so that its members are not a part
// of its interface ...
int non_aggregate() { Priv v = Priv(); return v.get(); }
int non_aggregate_member() { HasPriv v = HasPriv(); return v.k; }
int defaulted() { Dflt v = Dflt(); return v.x; }
int braces() { Dflt v{}; return v.x; }

// ... where the constructor is not trivial, so that it runs after the
// zero-initialization ...
struct DefaultMember { int a = 23; int b; };
struct Virtual { int x; virtual void f() {} };
struct OutOfClass { int x; OutOfClass(); };
OutOfClass::OutOfClass() = default;
struct NonTrivialMember { OutOfClass o; int k; };
int default_member() { DefaultMember v = DefaultMember(); return v.a + v.b; }
int a_virtual() { Virtual v = Virtual(); return v.x; }
int non_trivial_member() { NonTrivialMember v = NonTrivialMember(); return v.k; }

// ... and where there is no zero-initialization.
int user_provided() { OutOfClass v = OutOfClass(); return 0; }
int default_init() { Z v; v.x = 1; return v.x; }
