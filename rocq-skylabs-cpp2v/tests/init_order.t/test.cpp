// The order of initialization of the variables with static storage
// duration ([basic.start.dynamic]). cpp2v prints the variables with
// ordered initialization in definition order ([Dinit_order]). The native
// program prints the order in which Clang initializes the variables.
int log_init(const char *name);

int a = log_init("a");
namespace ns {
int b = log_init("b");
}
struct S {
    static int m;                        // Ordered: defined below.
    static inline int i = log_init("i"); // Inline: partially-ordered.
    static constexpr int c = 1;          // Inline: partially-ordered.
};
template <typename T> struct TS {
    static int t;
};
template <typename T> int TS<T>::t = log_init("t"); // Unordered.
template <typename T> int vt = log_init("vt");      // Unordered.
template <> int vt<char> = log_init("vt_char");     // Explicit specialization.
inline int inl = log_init("inl");                   // Partially-ordered.
extern int d;                                       // Defined below.
int S::m = log_init("m") + TS<int>::t + vt<int> + vt<char>;
namespace {
int anon = log_init("anon");
}
static int st = log_init("st");
extern "C" {
int c_var = log_init("c_var");
}
struct P {
    int v;
    P(const char *name) : v(log_init(name)) {}
};
P prio __attribute__((init_priority(200)))("prio"); // Clang and GCC: first.
int weak_var __attribute__((weak)) = log_init("weak_var");
int d = log_init("d");
int zero;        // Static initialization only.
const int k = 3; // Static initialization only.
thread_local int tls = log_init("tls");
int f() {
    static int local = log_init("local");
    return local + tls + S::i + S::c + inl + anon + st + zero + k + prio.v;
}
namespace ns { // Reopened.
int e = log_init("e") + f();
}

#ifdef NATIVE_ORACLE
#include <cstdio>
int log_init(const char *name) {
    std::puts(name);
    return 0;
}
int main() {}
#endif
