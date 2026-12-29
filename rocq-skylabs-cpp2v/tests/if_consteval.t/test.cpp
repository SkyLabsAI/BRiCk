constexpr int consteval_else() { if consteval { return 1; } else { return 2; } }
constexpr int not_consteval_else() { if !consteval { return 1; } else { return 2; } }
constexpr int consteval_only() { if consteval { return 1; } return 3; }
constexpr int not_consteval_only() { if !consteval { return 1; } return 3; }
constexpr int not_keyword() { if not consteval { return 1; } else { return 2; } }
template <int N> constexpr int in_template() { if !consteval { return 1; } else { return 2; } }
int instance() { return in_template<0>(); }

#ifdef NATIVE_ORACLE
/* The first number is the result at compile time, the second at run time. */
#define CHECK(f, c, r) static_assert(f() == c); if (f() != r) return 1
int main() {
  CHECK(consteval_else, 1, 2);
  CHECK(not_consteval_else, 2, 1);
  CHECK(consteval_only, 1, 3);
  CHECK(not_consteval_only, 3, 1);
  CHECK(not_keyword, 2, 1);
  CHECK(in_template<0>, 2, 1);
  return 0;
}
#endif
