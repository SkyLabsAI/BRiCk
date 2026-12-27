// Bit-fields as members of classes ([mem_bitfield], [bitfield_runs]) and
// bit-field accesses ([Ebitfield]). A class with a bit-field that BRiCk does
// not support is opaque ([Gopaque]), and none of its bit-fields is described.

struct S {
    int a : 3;      // run "a" = {a, b, u}
    int b : 5;
    unsigned u : 4;
    int plain;      // a non-bit-field member ends a run
    int c : 2;      // run "c" = {c}
    int : 0;        // a zero-width bit-field ends a run
    int d : 4;      // run "d" = {d, e}
    int : 3;        // unnamed padding: part of run "d", no entry
    int e : 1;
};

struct Bad {
    int x : 3;          // run "x" = {x, f}: unsupported, f is a bool
    bool f : 1;
    char sep;
    mutable int m : 2;  // run "m" = {m, k}: unsupported, m is mutable
    int k : 2;
    char sep2;
    unsigned ok : 4;    // run "ok" = {ok}: supported, but the class is opaque
};

struct Kinds {
    unsigned char n : 4;  // run "n" = {n, s, big}: supported
    signed char s : 3;
    long long big : 40;
    int sep;
    char ch : 3;          // run "ch": unsupported, BRiCk's plain char is not [Vint]
    int sep2;
    int w : 40;           // run "w": unsupported, wider than its type
};

// An aligned typedef in the type of a bit-field: the bit-field has no
// address, so cpp2v prints its type without the alignment.
typedef int AI __attribute__((aligned(8)));
struct Aligned {
    AI a : 3;
    int b;
};

int al_ops(Aligned &x, Aligned &y, bool c) {
    x.a = 1;
    x.a += 2;
    ++x.a;
    x.a--;
    (c ? x.a : y.a) = 3;
    return x.a;
}

union U {               // bit-fields of unions are unsupported
    unsigned lo : 4;
    unsigned all : 8;
};

int rd(const S &s) { return s.a; }
unsigned rd_arrow(const S *p) { return p->u; }
void wr(S &s, int v) { s.a = v; }
void compound(S &s) { s.b += 3; }
int pre_inc(S &s) { return ++s.a; }
int post_inc(S &s) { return s.a++; }
void comma_wr(S &s, int x) { (x, s.a) = 1; }
void assign_assign(S &s) { (s.a = 1) = 2; }
int cond_rd(S &s, int &x, bool c) { return c ? s.a : x; }
void cond_wr(S &s, int &x, bool c) { (c ? s.a : x) = 9; }
void discard(S &s) { s.a; }
int rd_bad(Bad &b) { return b.x + b.m + b.ok; }
unsigned rd_union(U &u) { return u.lo; }

// Nesting. Every parent and consumer of a bit-field glvalue has its own
// node, and these nest to any depth; ordinary glvalues keep the standard
// nodes, also next to bit-field ones.
void nest_wr(S &s, int &x, int &y, bool c1, bool c2) {
    (c1 ? (x, s.a) : (c2 ? y : s.b)) = 1;
}
int nest_rd(S &s, int &x, bool c) { return (x, c ? (s.a = 1) : x); }
void nest_inc(S &s, int &x) { ++(x, (++s.a += 1)); }
void post_cond(S &s, int &x, bool c) { (c ? s.a : x)++; }
void discard2(S &s, int &x) {
    s.a = 1;
    (x, s.b);
}
void plain(int &x, int &y, bool c) {
    (c ? x : y) = 1;
    (x, y) = 2;
    ++(x = 3);
    y++;
}
// Decrements, and a read through parentheses, which are transparent.
int decs(S &s) { --s.a; s.b--; return (s.a); }
// The bit-field is only an operand here, not the result.
int operand_only(S &s, int &x, bool c) { return (s.a, x) + (c ? s.a + 0 : x); }
// In a template, a type-dependent assignment keeps its ordinary node; the
// increment is not dependent.
template<class X> void tmpl(S &s, X x) { s.a = x; s.a += x; ++s.a; }
// A full-expression that destroys a temporary: the cleanup has its own node
// when its result is a bit-field glvalue, and is ordinary under a
// conversion.
struct Tmp {
    ~Tmp();
    int v;
};
Tmp mk_tmp();
void cleanup(S &s) { s.a = mk_tmp().v; }
int cleanup_rd(S &s) { return s.a = mk_tmp().v; }
