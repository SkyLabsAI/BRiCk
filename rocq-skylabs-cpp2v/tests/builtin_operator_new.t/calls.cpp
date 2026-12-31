#include <new>
using A = std::align_val_t;
void *n1(unsigned long n) { return __builtin_operator_new(n); }
void *n2(unsigned long n) { return __builtin_operator_new(n, A(64)); }
void *n3(unsigned long n) { return __builtin_operator_new(n, std::nothrow); }
void *n4(unsigned long n) { return __builtin_operator_new(n, A(64), std::nothrow); }
void d1(void *p) { __builtin_operator_delete(p); }
void d2(void *p) { __builtin_operator_delete(p, 8ul); }
void d3(void *p) { __builtin_operator_delete(p, A(64)); }
void d4(void *p) { __builtin_operator_delete(p, 8ul, A(64)); }
void d5(void *p) { __builtin_operator_delete(p, std::nothrow); }
void d6(void *p) { __builtin_operator_delete(p, A(64), std::nothrow); }

// The extension of tcmalloc.
enum class __hot_cold_t : unsigned char {};
void *operator new(std::size_t, __hot_cold_t);
void *n5(unsigned long n) { return __builtin_operator_new(n, __hot_cold_t(1)); }
