namespace lib {
int init();
int dynamic = init();
int constant = 0;
static int internal_dynamic = init();
inline int inline_dynamic = init();

struct Object {
    Object();
    ~Object();
};
static Object object;

struct Owner {
    static inline int member_dynamic = init();
};

// No object file has these if nothing uses them.
const int unused_const = 1;
static int unused_static = 2;
inline int unused_inline = 3;
extern int unused_extern;
template <typename T> T unused_template = init();
} // namespace lib
