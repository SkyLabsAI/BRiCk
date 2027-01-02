// Undefined behavior: an indeterminate pointer to member in storage from malloc. Claude (an AI) wrote this file.
extern "C" void *malloc(__SIZE_TYPE__);
struct S { int x; int y; };
int h_uninit() { auto *p = (int S::**)malloc(sizeof(int S::*)); S s{1, 2}; return s.**p; } // undefined behavior
