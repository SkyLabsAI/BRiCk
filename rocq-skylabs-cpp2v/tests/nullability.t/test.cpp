// `_Nonnull` and `_Nullable` have no effect on the program. Clang adds
// `_Nonnull` to parameters of builtin functions of the C library.
extern "C" int printf(const char *, ...);
extern "C" int sscanf(const char *, const char *, ...);
extern "C" int marked(const char *_Nonnull s);
typedef int *_Nonnull P;
struct S { int *_Nullable field; };
template <class T> T *_Nonnull identity(T *_Nonnull p) { return p; }
int *_Nullable types(P p, S s, int array[_Nonnull]) {
  int *_Null_unspecified local = identity(p);
  return local ? s.field : array;
}
int calls(int x) { return printf("%d", x) + sscanf("1", "%d", &x) + marked("a"); }

// These attributes permit optimizations, so cpp2v prints them.
__attribute__((nonnull)) int parameter(int *p);
__attribute__((returns_nonnull)) int *result();
int kept(int *p) { return parameter(p) + *result(); }
