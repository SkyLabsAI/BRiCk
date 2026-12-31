// Pointers to members in storage from malloc. Claude (an AI) wrote this file.
extern "C" void *malloc(__SIZE_TYPE__);
extern "C" void free(void *);
extern "C" void *memcpy(void *, const void *, __SIZE_TYPE__);
struct S { int x; int y; int f() { return 1; } int g() { return y; } };
int h_data() { auto *p = (int S::**)malloc(sizeof(int S::*)); *p = &S::y; S s{1, 2}; int r = s.**p; free(p); return r; } // 2
int h_fun() { using F = int (S::*)(); F *p = (F *)malloc(sizeof(F)); *p = &S::g; S s{1, 2}; int r = (s.**p)(); free(p); return r; } // 2
int h_null() { auto *p = (int S::**)malloc(sizeof(int S::*)); *p = nullptr; int r = *p == nullptr; free(p); return r; } // 1
int h_null_fun() { using F = int (S::*)(); F *p = (F *)malloc(sizeof(F)); *p = nullptr; int r = *p == nullptr; free(p); return r; } // 1
int h_array() { using F = int (S::*)(); F *p = (F *)malloc(3 * sizeof(F)); p[0] = &S::f; p[2] = &S::g; p[1] = p[2]; S s{1, 5}; int r = (s.*p[0])() * 10 + (s.*p[1])(); free(p); return r; } // 15
int h_memcpy() { using F = int (S::*)(); F a = &S::g; F *p = (F *)malloc(sizeof(F)); *p = &S::f; memcpy(p, &a, sizeof a); S s{1, 2}; int r = (s.**p)(); free(p); return r; } // 2
int h_size() { return (int)(sizeof(int S::*) * 100 + sizeof(int (S::*)())); } // 816
