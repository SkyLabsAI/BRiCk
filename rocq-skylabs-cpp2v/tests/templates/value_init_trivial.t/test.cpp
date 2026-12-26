// Value initialization in a template: the pattern has the same terms as an
// instance, if the types do not depend on the template parameters.
struct Z { int x; };
union U { int i; char c; };
struct H { Z z; int a[2]; U u; Z zs[2]; };
template<class T> int f() { Z z = Z(); H h = H(); T t = T(); auto p = new Z[2](); return z.x; }
template<class T> struct C { Z z; C() : z() {} };
int g() { C<int> c; return f<int>(); }
