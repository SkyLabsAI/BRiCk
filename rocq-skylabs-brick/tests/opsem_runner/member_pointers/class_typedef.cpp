// The class of a pointer to member through a typedef with qualifiers or an alignment: the same type. Claude (an AI) wrote this file.
struct S { int x; int y; int g() { return y; } int S::*link; };
typedef const S CS; typedef volatile S VS; typedef S AS __attribute__((aligned(16)));
typedef int S::*PM; typedef int S::*APM __attribute__((aligned(16)));
int q_throw() { try { throw &S::y; } catch (int CS::*pm) { S s{1, 2}; return s.*pm; } catch (...) { return 7; } return 0; } // 2
int q_throw_const() { try { throw &S::y; } catch (const int CS::*pm) { S s{1, 2}; return s.*pm; } catch (...) { return 7; } return 0; } // 2
int q_throw_ref() { try { throw &S::y; } catch (int CS::*&pm) { return 2; } catch (...) { return 7; } return 0; } // 2
int q_throw_volatile() { try { throw &S::y; } catch (int VS::*pm) { return 2; } catch (...) { return 7; } return 0; } // 2
int q_throw_aligned() { try { throw &S::y; } catch (int AS::*pm) { S s{1, 2}; return s.*pm; } catch (...) { return 7; } return 0; } // 2
int q_throw_from() { int CS::*q = &S::y; try { throw q; } catch (const int S::*pm) { S s{1, 2}; return s.*pm; } catch (...) { return 7; } return 0; } // 2
int q_throw_nested() { try { throw &S::link; } catch (int CS::*S::*pm) { return 2; } catch (...) { return 7; } return 0; } // 2
int q_throw_ptr() { PM q = &S::y; try { throw &q; } catch (int CS::**pp) { S s{1, 2}; return s.**pp; } catch (...) { return 7; } return 0; } // 2
int q_throw_apm() { APM q = &S::y; try { throw q; } catch (const int S::*pm) { return 2; } catch (...) { return 7; } return 0; } // 2
int q_catch_apm() { try { throw &S::y; } catch (APM pm) { return 2; } catch (...) { return 7; } return 0; } // 2
struct T { int x; };
int q_throw_other() { try { throw &S::y; } catch (int T::*pm) { return 7; } catch (const long CS::*pm) { return 8; } catch (...) { return 2; } return 0; } // 2
int CS::*g1; int (CS::*g2)(); struct W { int CS::*a; int CS::*b[2]; } g3; APM g4;
int q_zero() { return g1 == nullptr; }                                                 // 1
int q_zero_fun() { return g2 == nullptr; }                                             // 1
int q_zero_mem() { return (g3.a == nullptr) + 2 * (g3.b[1] == nullptr); }              // 3
int q_zero_apm() { return g4 == nullptr; }                                             // 1
int q_null_cast() { PM p = (int CS::*)nullptr; return p == nullptr; }                  // 1
int q_null_init() { int CS::*p = nullptr; return p == nullptr; }                       // 1
int q_value_init() { int CS::*p = {}; return p == nullptr; }                           // 1
int q_throw_nullptr() { try { throw nullptr; } catch (int CS::*pm) { return pm == nullptr; } return 0; } // 1
static int va(int n, ...) { __builtin_va_list ap; __builtin_va_start(ap, n); int CS::*pm = __builtin_va_arg(ap, int CS::*); __builtin_va_end(ap); S s{1, 2}; return s.*pm; }
int q_varargs() { return va(1, &S::y); }                                               // 2
int q_ref() { PM p = &S::y; int CS::*&r = p; S s{1, 2}; return s.*r; }                 // 2
extern "C" void *memcpy(void *, const void *, __SIZE_TYPE__);
int q_memcpy() { int CS::*a = &S::y, CS::*b, CS::*n = nullptr, CS::*m; memcpy(&b, &a, sizeof a); memcpy(&m, &n, sizeof n); S s{1, 2}; return s.*b * 10 + (m == nullptr); } // 21
int q_zero_eq() { return g1 == g3.a; }                                                 // 1
int q_zero_eq_fun() { int (CS::*n)() = g2; return n == g2; }                           // 1
