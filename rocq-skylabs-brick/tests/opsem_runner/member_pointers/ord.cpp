// Evaluation order of .*, ->* and of calls through them. Claude (an AI) wrote this file.
static int trace;
static int mark(int k) { trace = trace * 10 + k; return k; }
struct S { int x; int f(int a, int b) { return x + a + b; } };
static S gs{1};
static S &obj() { mark(1); return gs; }
static S *ptr() { mark(1); return &gs; }
typedef int S::*PM; typedef int (S::*PF)(int, int);
static PM pm() { mark(2); return &S::x; }
static PF pf() { mark(2); return &S::f; }
int o_dot() { trace = 0; obj().*pm(); return trace; }                                 // 12
int o_arrow() { trace = 0; ptr()->*pm(); return trace; }                              // 12
int o_call() { trace = 0; (obj().*pf())(mark(3), 0); return trace; }                  // 123
int o_call_arrow() { trace = 0; (ptr()->*pf())(mark(3), 0); return trace; }           // 123
int o_assign() { trace = 0; obj().*pm() = mark(3); int r = trace; gs.x = 1; return r; } // 312 since C++17
