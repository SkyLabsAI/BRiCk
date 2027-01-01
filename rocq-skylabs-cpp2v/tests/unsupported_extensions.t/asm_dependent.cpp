// Constant expressions as the strings of an assembly block (clang 21). If a
// string depends on a template parameter, clang cannot give its text.
struct Str {
  const char *text;
  unsigned long length;
  constexpr const char *data() const { return text; }
  constexpr unsigned long size() const { return length; }
};
template<typename T> void code() { asm volatile((T::str)); }
template<typename T> void input(int x) { asm volatile("nop" :: (T::str)(x)); }
template<typename T> void output(int x) { asm volatile("nop" : (T::str)(x)); }
template<typename T> void clobber() { asm volatile("nop" ::: (T::str)); }
void not_dependent(int x) {
  asm volatile((Str{"nop", 3}) :: (Str{"r", 1})(x) : (Str{"cc", 2}));
}
