// Uses of an aligned attribute that cpp2v does not support. GCC and Clang disagree on
// the alignment in most of them, or both ignore the attribute.
#define LOW __attribute__((aligned(1)))
#define HIGH __attribute__((aligned(64)))
typedef int I1 LOW;
typedef int I64 HIGH;
struct S { int a; int b; };
typedef S S1 LOW;
typedef S S64 HIGH;
template <class T> using Id = T;
extern bool c; extern int i; extern I1 *p;

// A compiler ignores the attribute.
using Trailing = int LOW;
template <class T> using AliasTemplate LOW = T;
void cast(int (&a)[1]) { (void)static_cast<int (LOW &)[1]>(a); }
int brackets[2] [[gnu::aligned(1)]];
typedef int Vector __attribute__((aligned(64), vector_size(16)));
enum LOW Enumeration : int { };
int defined;
extern int defined LOW;
template <class T> struct Explicit { T m; };
template struct HIGH Explicit<int>;

// GCC gives the attribute to a part of the type.
int *HIGH *part;
struct Star { char c; int *LOW m; };

// Several alignments
struct HIGH __attribute__((aligned(4))) TwoAttributes { int m; };
typedef int TwoAlignments HIGH LOW;
template <class... T> struct alignas(T...) Pack { char c; };
Pack<long, char> pack;
typedef int Redeclared;
typedef I1 Redeclared;
typedef S64 *RedeclaredPointer;
typedef S *RedeclaredPointer;
template <class T> using RedeclaredAlias = int;
template <class T> using RedeclaredAlias = I1;
int *redeclared();
I1 *redeclared();
extern int *redeclared_variable;
extern I1 *redeclared_variable;
template <class T> struct Members { typedef T low LOW; static T *redeclared_member(); };
template <class T> typename Members<T>::low *Members<T>::redeclared_member() { return 0; }

// An object, a reference, a parameter or a result of such a type
I1 object;
I1 array[2];
I64 *raised;
S1 *class_pointer;
int parameter(I1 x) { return x; }
int reference(const I1 &r) { return r; }
I1 result(); int use_result() { return result(); }
void local() { static I1 x; }
void handler() { try { } catch (I1 x) { } }
enum class Underlying : I1 { e };
struct Derived : S64 { char d; };
struct Raised { char c; I64 m; };
struct ClassMember { char c; S1 m; };
struct Flexible { char c; I1 m[]; };
struct BitField { char c; I1 b : 5; };
struct BitFieldAttribute { int a : 2; int b : 30 LOW; };
struct Overlapping { char c; [[no_unique_address]] I1 m; };
typedef I1 Mode __attribute__((mode(DI)));
typedef int S::*MemberPointer LOW;
MemberPointer member_pointer;

// Expressions
int value() { return (I1)5; }
int temporary(const int &r);
int bind() { return temporary((int)*p); }
void cast_class(S &a, S &b) { static_cast<S64 &>(a) = b; }
void cast_pointer(int *a) { *static_cast<I64 *&>(a) = 1; }
void cast_const(S &a, S &b, S *q) { a = static_cast<const S64 &>(b); *static_cast<S64 *const &>(q) = b; }
using Reference = const S64 &;
int cast_braces(const S &a) { return Reference{a}.b; }
S prvalue() { return S1(); }
I1 *allocate() { return new I1; }
void deallocate(I1 *q) { delete q; }
unsigned long alignment() { return alignof(I1) + __alignof__(*p); }
alignas(I1) char aligned_as;
extern int low_variable LOW;
unsigned long variable_alignment() { return __alignof__(low_variable); }
struct ReferenceMember { int &m HIGH; };
unsigned long member_alignment(ReferenceMember &r) { return __alignof__(r.m); }
struct Low { I1 m; };
struct Natural { int m; };
struct HIGH Aligned { int m; };
bool layouts = __is_layout_compatible(Low, Natural) || __is_layout_compatible(Aligned, Natural);
int atomic(I1 *q) { return __atomic_load_n(q, __ATOMIC_SEQ_CST); }
void capture(Low &s) { auto [x] = s; [x] { }(); }
struct LowArray { I1 a[1]; };
void copy_array(LowArray &s, int (&b)[1]) { auto [x] = c ? s.a : b; }
int range(LowArray &s) { int r = 0; for (int x : s.a) r += x; return r; }

// GCC ignores the typedef, or gives the expression another type.
auto deduced = *p;
auto deduced_pointer = p;
auto deduced_result() { return *p; }
Id<I1 *> alias;
template <class T = I1> struct Default { };
template <class T> concept LowAlignment = alignof(T) == 1;
constexpr bool satisfied = LowAlignment<I1>;
template <class T, int = alignof(decltype(*T().p + 0))> int signature(T);
template <class T> concept Attribute = __alignof__(T::m) == 1;
template <class T, int N> struct Partial { };
template <class T> struct Partial<T, alignof(decltype(T().m + 1))> { int m; };
template <class T> using Sum = decltype(T().m + 1);
struct SumMember { char c; Sum<Low> m; };
template <auto P> struct Auto { };
Auto<(I1 *)&defined> auto_argument;
__typeof__(c ? *p : i) conditional;
decltype(*p + 1) sum;
template <class T> using Buffer = char[alignof(T)];
Buffer<I64> buffer;

// A function without a definition, in a concept
int in_concept(I1);
template <class T> concept Call = sizeof(in_concept(T())) == 4;
constexpr bool call = Call<int>;
