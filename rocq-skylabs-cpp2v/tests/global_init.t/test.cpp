// How cpp2v prints the initializers of variables with static storage
// duration. Program startup ([wp_program] in BRiCk's logic/program.v) runs
// the [global_init.Init] and [global_init.NoInit] ones.
struct S {
    static int decl_only;      // Declared here, defined in a different unit.
    static const int N = 5;    // In-class initializer, defined below.
    static inline int inl = 3; // Inline definition.
};
const int S::N;
int zero;                // Definition: zero-initialized.
extern int ext;          // Defined in a different unit.
int expr = 7;            // Definition with an initializer.
thread_local int tls = 1; // Each thread runs this initializer.
thread_local int tls0;    // Each thread zero-initializes this.
int f() {
    static int local = 0; // Initialized on the first call of f.
    thread_local int tls_local = 2;
    return local + S::decl_only + S::N + S::inl + zero + ext + expr;
}
