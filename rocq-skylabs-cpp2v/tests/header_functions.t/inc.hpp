// Clang emits these functions in each object file that includes this file.
struct Reached {};
inline Reached reached_inline() { return {}; }

int external() { reached_inline(); return 1; }
extern "C" int external_c() { return 2; }
namespace ns { int external_ns() { return 3; } }
__attribute__((constructor)) static void runs_before_main() {}

struct Record { void method(); };
void Record::method() {}

template<typename T> int specialized(T) { return 4; }
template<> int specialized<int>(int) { return 5; }

// Clang does not emit these functions, as nothing uses them.
int dead_declaration();
inline int dead_inline() { return 6; }
static int dead_static() { return 7; }
constexpr int dead_constexpr() { return 8; }
template<typename T> int dead_template(T) { return 9; }
struct DeadRecord { void dead_method() {} };
