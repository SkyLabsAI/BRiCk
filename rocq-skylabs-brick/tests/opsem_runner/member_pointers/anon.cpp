// Members of unions, anonymous unions and anonymous structs. Claude (an AI) wrote this file.
union U { int a; unsigned b; struct { int s, t; } st; };
int u_read() { U u; u.a = 5; int U::*pm = &U::a; return u.*pm; }                      // 5
int u_write() { U u{3}; int U::*pm = &U::a; u.*pm = 6; return u.a; }                  // 6
struct B { union { int au; int av; }; struct { int as; int at; }; int plain; };
int a_union() { B b; b.au = 4; int B::*pm = &B::au; return b.*pm; }                   // 4
int a_struct() { B b; b.at = 5; int B::*pm = &B::at; return b.*pm; }                  // 5
int a_plain() { B b; b.plain = 6; int B::*pm = &B::plain; return b.*pm; }             // 6
int a_eq_struct() { return (&B::as == &B::at) + 2 * (&B::as != &B::at); }             // 2
int a_eq_union() { return (&B::au == &B::av) + 2 * (&B::au != &B::av); }              // 1
int a_eq_mixed() { return (&B::au == &B::plain) + 2 * (&B::as == &B::as); }           // 2
