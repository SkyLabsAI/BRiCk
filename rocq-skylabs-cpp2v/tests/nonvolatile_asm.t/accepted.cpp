#ifdef __x86_64__
#include <immintrin.h> // has such blocks, in functions that the program does not use
#endif

// Each of these blocks is volatile.
asm(".globl marker; marker:");
int f(int x) {
    asm volatile("nop" : "+r"(x));
    asm("nop" : : "r"(x));
    asm("nop");
    asm goto("nop" : "+r"(x) : : : label);
label:
    return x;
}
