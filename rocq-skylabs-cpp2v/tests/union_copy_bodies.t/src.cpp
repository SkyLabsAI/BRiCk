// A union's defaulted copy/move operations copy its object representation,
// but clang's AST bodies are empty or [return *this;]. cpp2v prints them as
// [Some Defaulted], and the logic copies the active member's bytes.
union U { int a; char b; };

// A [[no_unique_address]] member may extend past the union's data size:
// [T] has size 8 but data size 5, and so does [N]. In [S], [c] sits at
// byte 5, inside [n.t], and [s.n = o.n] copies only 5 bytes. Copying the
// member's [sizeof] would be wrong, so these members get no body.
struct T { T() = default; int a; private: char b; };
union N { [[no_unique_address]] T t; int i; };
struct S { [[no_unique_address]] N n; char c; };
// [N2] is like [N], but the program does not use its copy/move operations.
// They also get no body.
union N2 { [[no_unique_address]] T t; int i; };

static_assert(sizeof(N) == 8 && __builtin_offsetof(S, c) == 5);

// A [const] member is a const object in every object of the union. The
// logic gives its bytes [const] ownership, so the constructors of [K] and
// [R] are [Defaulted]. Their assignment operators are deleted.
struct P { const int i; int j; };
union K { const int a; };
union R { const P p; };

// The members of [A] and [Q] are not [const], but have [const] subobjects.
// The logic has one ownership for all the bytes of the copied member, so
// these constructors get no body.
union A { const int a[2]; int x; };
union Q { P p; int x; };

void test_const(K &k, R &r, A &a, Q &q) {
  K k2{k};
  K k3{static_cast<K &&>(k)};
  R r2{r};
  R r3{static_cast<R &&>(r)};
  A a2{a};
  A a3{static_cast<A &&>(a)};
  Q q2{q};
  Q q3{static_cast<Q &&>(q)};
}

void test(U &u, U &v, S &s, S &o) {
  U w{u};
  U x{static_cast<U &&>(u)};
  u = v;
  u = static_cast<U &&>(v);
  N m{s.n};
  N k{static_cast<N &&>(s.n)};
  s.n = o.n;
  s.n = static_cast<N &&>(o.n);
}
