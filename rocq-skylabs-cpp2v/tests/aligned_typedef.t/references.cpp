// References to under-aligned types as parameters and results of functions. Clang
// assumes the natural alignment behind them, and GCC does not.
typedef int I1 __attribute__((aligned(1)));
struct alignas(32) S { char x; };
typedef S U __attribute__((aligned(1)));
struct Incomplete;
typedef Incomplete Incomplete1 __attribute__((aligned(1)));
typedef I1 Elements[2];
typedef int Array[2] __attribute__((aligned(1)));
typedef int I64 __attribute__((aligned(64)));
enum __attribute__((aligned(8))) Enumeration : char { };
typedef const I1 &Reference;
typedef const int &Reference;
typedef int Referent;
typedef I1 Referent;
typedef void Function(const I1 &);
typedef void Function(const int &);
struct P { int x; char c; I1 i; I1 a[2]; };

// Rejected.
void r_scalar(const I1 &r) { }
void r_rvalue(I1 &&);
void r_class(const U &) { }
void r_incomplete(Incomplete1 &);
void r_elements(const Elements &);
void r_unbounded(const I1 (&)[]);
void r_array(const Array &);
void r_second(int, const I1 &);
void r_transformed(const __remove_const(const I1) &);
void r_enumeration(Enumeration &);
void r_reference(Reference) { }
void r_referent(const Referent &);
void r_redeclared(const I1 &);
void r_redeclared(const int &) { }
I1 &r_result(P &p) { return p.i; }
template <class T> void r_template(T, const I1 &) { }
struct R {
    R(I1 &) { }
    operator I1 &();
    void operator+=(const I1 &);
    void operator()(const I1 &) const;
    virtual void method(const I1 &);
    static void fun(const I1 &);
};
struct Inheriting : R { using R::R; };
void operator-(R &, const I1 &);
void *operator new(__SIZE_TYPE__, const I1 &);
template <class T> struct Template { static void r_definition(const int &); };
template <class T> void Template<T>::r_definition(const I1 &r) { }
void *operator new(__SIZE_TYPE__, const char *, const int &);
void operator delete(void *, const char *, const I1 &) noexcept;
struct Throws { Throws(int); };

// The calls are rejected, also if the object has the natural alignment.
void c_scalar(P &p) { r_scalar(p.i); }
void c_natural(int &i) { r_scalar(i); }
void c_temporary() { r_scalar(5); }
void c_result(P &p) { r_result(p); }
void c_redeclared(int &i) { r_redeclared(i); }
void c_template(P &p) { r_template(1, p.i); }
template <class T> void c_in_template(P &p) { r_scalar(p.i); }
template void c_in_template<int>(P &);
void c_constructor(P &p) { new R(p.i); }
void c_inherited(P &p) { new Inheriting(p.i); }
void c_conversion(R &r) { (void)r.operator I1 &(); }
void c_member_operator(R &r, P &p) { r += p.i; }
void c_call_operator(R &r, P &p) { r(p.i); }
void c_operator(R &r, P &p) { r - p.i; }
void c_method(R &r, P &p) { r.method(p.i); }
void c_static(P &p) { R::fun(p.i); }
void c_lambda(P &p) { [](I1 &) { }(p.i); }
void c_pointer(void (*f)(const I1 &), P &p) { f(p.i); }
void c_reference(void (&f)(const I1 &), P &p) { f(p.i); }
void c_pointer_typedef(Function *f, int &i) { f(i); }
void c_pointer_result(I1 &(*f)()) { f(); }
void c_member_pointer(void (R::*f)(const I1 &), R &r, P &p) { (r.*f)(p.i); }
void c_placement_new(P &p) { new (p.i) char; }
void c_placement_delete(int &i) { new ("", i) Throws(1); }
void c_definition(int &i) { Template<int>::r_definition(i); }

// The names of the functions are rejected.
void take(void (*)(const I1 &));
void take_member(void (R::*)(const I1 &));
void n_function() { take(r_scalar); }
void n_address() { take(&r_scalar); }
void n_static(R &r) { take(r.fun); }
void n_member() { take_member(&R::method); }

// Supported.
void s_pointer(I1 *);
void s_value(I1);
void s_pointer_ref(I1 *const &);
void s_natural(const int &);
void s_over(const I64 &);
template <int N> void s_bound(int (&)[N]) { }
template <class T> void s_template(T &) { }
void k_pointer(P &p) { s_pointer(&p.i); }
void k_value(P &p) { s_value(p.i); }
void k_pointer_ref(I1 *p) { s_pointer_ref(p); }
void k_natural(P &p) { s_natural(p.i); }
void k_over(I64 &r) { s_over(r); }
void k_bound() { extern int array[2]; s_bound(array); }
void k_template(P &p) { s_template(p.i); }
void k_pointer_natural(void (*f)(I1 &), void (*g)(int &), P &p) { (p.x ? f : g)(p.i); }
void k_callback(void (*f)(const I1 &)) { take(f); }
void k_load(const I1 *p, int &i) { i = *p; }
void k_local(P &p) { I1 &r = p.i; r = 1; [&r] { r = 2; }(); }
