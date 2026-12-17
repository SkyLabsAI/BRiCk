struct Record { int i; };
typedef Record low_record __attribute__((aligned(1)));
using record_ptr = const low_record *;
union Union { int i; };
using high_union __attribute__((aligned(16))) = Union;
typedef short high_array[3] __attribute__((aligned(16)));
using array_ptr = high_array *;

void take_alias(record_ptr);
void take_ptr(const low_record *);
void take_union(high_union *);
void take_array(high_array *);
const low_record *g_ptr;
struct Holder { high_union *h; array_ptr a; };
