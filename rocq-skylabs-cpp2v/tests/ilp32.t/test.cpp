// The reproducer of SkyLabsAI/BRiCk#595.
long f(long x) { return x; }

struct S {
    long a;
    long b;
    long long c;
};

unsigned long size_of_long() { return sizeof(long); }
unsigned long align_of_long() { return alignof(long); }
long diff(int *p, int *q) { return p - q; }

// A packed struct, whose long member is under-aligned.
struct __attribute__((packed)) P {
    char c;
    long l;
};
long get(P *p) { return p->l; }
long &ref(P *p) { return p->l; }
