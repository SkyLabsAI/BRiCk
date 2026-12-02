struct Record { int i; };
typedef Record low_record __attribute__((aligned(1)));
typedef Record high_record __attribute__((aligned(16)));
typedef int high_int __attribute__((aligned(16)));
typedef int high_ints[2] __attribute__((aligned(16)));

#pragma pack(push, 4)
struct Packed { char c; high_int n; high_ints a; };
struct PackedRecord { char c; high_record r; };
#pragma pack(pop)
static_assert(alignof(Packed) == 4, "packed record");
static_assert(__builtin_offsetof(Packed, n) == 4, "packed scalar field");
static_assert(__builtin_offsetof(Packed, a) == 8, "packed array field");
static_assert(__builtin_offsetof(PackedRecord, r) == 4, "packed class field");
unsigned long a_scalar(Packed *p) { return alignof(p->n); } // GNU extension
unsigned long a_array(Packed *p) { return alignof(p->a); } // GNU extension
int read(Packed *p) { return p->n + p->a[1]; }

struct Big { long a[6]; };
typedef Big high_big __attribute__((aligned(32)));
long by_value(high_big b) { return b.a[0]; }

void callback(low_record *);
void take(void (*)(Record *));
void pass() { take(callback); }
void (*convert(void (*f)(low_record *)))(Record *) { return f; }
