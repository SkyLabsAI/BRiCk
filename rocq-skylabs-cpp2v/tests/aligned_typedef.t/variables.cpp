// Attributes on the declaration of a variable. Clang takes the alignment of the
// variable from the declaration that it sees.

// The definition is not here.
extern int g_extern __attribute__((aligned(32)));
int extern_over() { return g_extern; }
int *address_over() { return &g_extern; }
struct S { static int m __attribute__((aligned(32))); };
int member_over(S &s) { return s.m; }
// A weak definition may be replaced by a less aligned one.
int g_weak __attribute__((weak, aligned(32)));
int weak_over() { return g_weak; }

// Supported.
int g_def __attribute__((aligned(32)));
int def_over() { return g_def; }
int var_over() { int x __attribute__((aligned(32))) = 1; x += 2; return [&x] { return x; }(); }
struct HasX { int x __attribute__((aligned(32))); };
int field_over(HasX *h) { return h->x; }
extern int g_low __attribute__((aligned(1)));
int extern_low() { return g_low; }
// C++ requires the definition of an alignas variable to repeat the alignas.
alignas(32) extern int g_alignas;
int alignas_ok() { return g_alignas; }
extern int &g_reference __attribute__((aligned(8)));
int reference_ok() { return g_reference; }
struct alignas(32) Class { int x; };
extern Class g_class;
int class_ok() { return g_class.x; }
