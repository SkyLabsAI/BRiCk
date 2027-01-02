typedef unsigned short u16a __attribute__((aligned(1)));

unsigned long a_plain() { return alignof(int); }
struct __attribute__((packed)) V { char c; short s; };
unsigned long a_member(V *v) { return alignof(v->s); } // GNU extension

struct __attribute__((packed)) P {
    char c;
    int i;
    const short s;
    unsigned long long a[2];
};
#pragma pack(push, 2)
struct Q { char c; int i; };
#pragma pack(pop)
struct U { char c; u16a u; };
enum E1 : int { e1 };
struct __attribute__((packed)) SE { char c; E1 e; };
struct S { int i; };
struct __attribute__((packed)) R { char c; S s; };

// Variables with an attribute that lowers the alignment
unsigned short g_under __attribute__((aligned(1)));
extern unsigned short g_inc[] __attribute__((aligned(1)));
// BRiCk cannot type this one: unsupported type.
S g_rec __attribute__((aligned(1)));

// Accesses to a packed field: reads, assignments and compound assignments are
// printed at the field's Trealigned type; addresses and references go through
// checked casts to the natural type.
int read_i(P *p) { return p->i; }
void write_i(P *p) { p->i = 5; }
int *addr_i(P *p) { return &p->i; }
int &ref_i(P *p) { return p->i; }
void inc_i(P *p) { p->i += 1; }
int chain_i(P *p) { return p->i = 3; }
