// The supported uses of an aligned attribute.
typedef int I1 __attribute__((aligned(1)));
typedef long L4 __attribute__((aligned(4)));
typedef char *P1 __attribute__((aligned(1)));
__attribute__((aligned(1))) typedef int Front;
using Alias __attribute__((aligned(1))) = int;
template <class T> struct Traits { typedef T low __attribute__((aligned(1))); };

// 1. Loads and stores through a pointer
int load(const void *p) { return *(const I1 *)p; }
void store(void *p, int v) { *(I1 *)p = v; }
void update(I1 *p) { *p += 1; ++*p; (*p)--; }
long index(const L4 *p, int i) { return p[i] + *(p + i); }
char load_pointer(P1 *p) { return **p; }
int load_front(Front *p, Alias *q, Traits<int>::low *r) { return *p + *q + *r; }
int array_parameter(I1 a[], I1 (*b)[2]) { return a[1] + (*b)[0]; }
I1 *next(I1 *p) { I1 *q = p; q++; return q; }
I1 *from_pointer(int *p) { return p; }
int *to_pointer(I1 *p) { return p; }
void take(I1 *, void (*)(I1 *), I1 *const &);
extern I1 *pointers[2];
int natural(const int &);
int to_reference(I1 *p) { return natural(*p); }
int captured(I1 *p) { return [p]() -> int { return *p; }(); }
int conditional(bool c, I1 *p, int i) { return c ? *p : i; }

// 2. Members
struct Members { char c; I1 i; I1 a[2]; const I1 k = 3; I1 *p; };
struct __attribute__((packed)) Packed { char c; L4 l; };
union Union { char c; I1 i; };
static_assert(sizeof(Members) == 32 && __builtin_offsetof(Members, i) == 1);
int member(Members *s) { s->i = 1; s->a[1] = s->i; return s->a[0]; }
I1 *member_address(Members &s) { return &s.i; }
Members copy(const Members &s) { return s; }
struct Volatile { volatile I1 a[2]; };
void assign(Volatile &s, Volatile &t) { s = t; s = static_cast<Volatile &&>(t); }
Members aggregate() { return Members{'a', 1, {2, 3}, 4, nullptr}; }
int lambda_type(Members &s) { return [&]() -> int { return s.a[0]; }(); }
int volatile_cast(Members &s) { return const_cast<const volatile I1 &>(s.i); }
template <class T> struct Decay { typedef T type; };
template <class T> using decay = typename Decay<T>::type;
template <class T, int = alignof(decay<T>)> void signature(T);
template <class T> struct Dependent { T t; Dependent() : t(1, 2) { } };

// 3. A typedef that repeats the natural alignment
typedef int Same __attribute__((aligned(4)));
typedef int SameArray[2] __attribute__((aligned(4)));
struct S { long a; };
typedef S SameClass __attribute__((aligned(8)));
Same same(Same x) { Same y = x; auto z = y; return z; }
int same_array(const SameArray &a) { SameArray b = {1, 2}; return a[0] + b[1]; }
SameClass same_class(SameClass &s) { return s; }

// Attributes on other declarations
struct __attribute__((aligned(16))) Class { char c; };
struct __attribute__((aligned(32))) VectorSize { char c[sizeof(float __attribute__((vector_size(16))))]; };
int declarators __attribute__((aligned(16))), vectors[sizeof(float __attribute__((vector_size(16))))];
typedef float Vector __attribute__((aligned(16), vector_size(16)));
struct TrailingClass { char c; } __attribute__((aligned(16)));
struct Declarations { char c; int m __attribute__((aligned(16))); alignas(8) int n; };
int variable __attribute__((aligned(16)));
int low_variable __attribute__((aligned(1)));
void function() __attribute__((aligned(16)));

// A typedef that has no use, or that has two declarations
typedef I1 *Twice;
typedef I1 *Twice;
typedef int Unused __attribute__((aligned(64)));
typedef struct { int a; } UnusedClass __attribute__((aligned(64)));

// A function that has no definition and no use, as in <pthread.h> with -fno-exceptions
typedef struct { void *p; } UnwindBuffer __attribute__((aligned));
extern "C" void only_declared(UnwindBuffer *, I1, const I1 &) __attribute__((weak));
I1 only_declared_result();
