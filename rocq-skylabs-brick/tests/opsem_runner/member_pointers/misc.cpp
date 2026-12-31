// Bytes, exceptions, varargs, typeid and other uses. Claude (an AI) wrote this file.
#include <typeinfo>
extern "C" void *memcpy(void *, const void *, __SIZE_TYPE__);
extern "C" int memcmp(const void *, const void *, __SIZE_TYPE__);
struct S { int x; int y; int f() { return 1; } int g() { return y; } };
int m_memcpy() { int S::*a = &S::y, S::*b; memcpy(&b, &a, sizeof a); return a == b; } // 1
int m_memcpy_fun() { int (S::*a)() = &S::g, (S::*b)(); memcpy(&b, &a, sizeof a); return a == b; } // 1
int m_bytes() { int S::*a = &S::y; long k; memcpy(&k, &a, sizeof k); return (int)k; } // 4 (ABI)
int m_bytes_null() { int S::*a = nullptr; long k; memcpy(&k, &a, sizeof k); return (int)k; } // -1 (ABI)
int m_throw() { S s{1, 2}; try { throw &S::y; } catch (int S::*pm) { return s.*pm; } return 0; } // 2
int m_throw_fun() { S s{1, 2}; try { throw &S::g; } catch (int (S::*pm)()) { return (s.*pm)(); } return 0; } // 2
int m_throw_nullptr() { try { throw nullptr; } catch (int S::*pm) { return pm == nullptr; } return 0; } // 1
int m_throw_const() { S s{1, 2}; try { throw &S::y; } catch (const int S::*pm) { return s.*pm; } catch (...) { return 5; } return 0; } // 2
static int va(int n, ...) { __builtin_va_list ap; __builtin_va_start(ap, n); int S::*pm = __builtin_va_arg(ap, int S::*); __builtin_va_end(ap); S s{1, 2}; return s.*pm; }
int m_varargs() { return va(1, &S::y); }                                              // 2
int m_typeid() { return typeid(int S::*) == typeid(int S::*); }                       // 1
int m_typeid2() { return typeid(&S::x) == typeid(&S::y); }                            // 1
int m_vol() { S s{1, 2}; int S::*volatile pm = &S::y; return s.*pm; }                 // 2
struct alignas(16) Al { int k; int v; };
int m_aligned() { Al a{1, 2}; int Al::*pm = &Al::v; return a.*pm; }                   // 2
struct Bt { S s[2]; };
int m_array_of_class() { Bt b{{{1, 2}, {3, 4}}}; S (Bt::*pa)[2] = &Bt::s; int S::*pm = &S::y; return (b.*pa)[1].*pm; } // 4
int m_swap() { int S::*a = &S::x, S::*b = &S::y; int S::*t = a; a = b; b = t; S s{1, 2}; return s.*a * 10 + s.*b; } // 21
int m_structured() { struct Pr { int S::*a; int S::*b; } p{&S::x, &S::y}; auto [u, v] = p; S s{1, 2}; return s.*u * 10 + s.*v; } // 12
int m_constexpr() { constexpr S s{1, 2}; constexpr int S::*pm = &S::y; constexpr int r = s.*pm; static_assert(r == 2); return r; } // 2
int m_consteval() { constexpr int S::*a = &S::x; static_assert(a != nullptr); static_assert(a == &S::x); return a != &S::y; } // 1
int m_switch() { S s{1, 2}; int S::*pm = &S::y; switch (s.*pm) { case 2: return 7; } return 0; } // 7
int m_stmt_expr() { S s{1, 2}; return s.*({ int S::*pm = &S::y; pm; }); }             // 2
int m_byte_uchar() { int S::*a = &S::y; return *(unsigned char *)&a; } // 4
int m_byte_loop() { int S::*a = &S::y, S::*b = &S::y; const unsigned char *p = (const unsigned char *)&a, *q = (const unsigned char *)&b; for (unsigned i = 0; i < sizeof a; i++) if (p[i] != q[i]) return 0; return 1; } // 1
int m_byte_loop_diff() { int S::*a = &S::y, S::*b = &S::x; const unsigned char *p = (const unsigned char *)&a, *q = (const unsigned char *)&b; for (unsigned i = 0; i < sizeof a; i++) if (p[i] != q[i]) return 0; return 1; } // 0
int m_byte_copy() { int S::*a = &S::y, S::*b; unsigned char *q = (unsigned char *)&b; for (unsigned i = 0; i < sizeof a; i++) q[i] = ((unsigned char *)&a)[i]; return a == b; } // 1
