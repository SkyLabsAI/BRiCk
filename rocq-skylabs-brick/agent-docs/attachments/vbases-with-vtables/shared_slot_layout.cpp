struct I { virtual int f() { return 0; } };           // nearly empty
struct C : virtual I { int x; int f() override { return 1; } };
struct L : virtual I { long l; };
struct G1 : C, L { };     // C first
struct G2 : L, C { };     // L first
int use(G1& a, G2& b, C& c) { return sizeof(a) + sizeof(b) + sizeof(c); }
