// A structured binding declaration with static or thread storage duration
// has one hidden variable (one for each thread with <<thread_local>>), which
// is initialized once. [Ddecompose] makes a new object each time.
namespace std {
  template <class T> struct tuple_size;
  template <unsigned long I, class T> struct tuple_element;
}
struct One { int a; };
struct Pair { int a; int b; };
struct Tup {
  int a; int b;
  template <unsigned long I> int& get() { return I == 0 ? a : b; }
};
namespace std {
  template <> struct tuple_size<Tup> { static const unsigned long value = 2; };
  template <unsigned long I> struct tuple_element<I, Tup> { using type = int; };
}

// Static or thread storage duration: unsupported.
int s_value() { static auto [x, y] = Pair{0, 0}; return ++x; }
int s_ref(Pair& p) { static auto& [x, y] = p; return ++x; }
int s_array() { static int arr[2] = {1, 2}; static auto [x, y] = arr; return ++x; }
int s_thread() { thread_local auto [x, y] = Pair{1, 2}; return ++x + y; }
int s_static_thread() { static thread_local auto [x, y] = Pair{1, 2}; return ++x + y; }
int s_for() { int r = 0; for (static auto [x, y] = Pair{0, 3}; x < y; ++x) ++r; return r; }
// A default member initializer can name the binding, and is printed in [h].
auto build() { static auto [x] = One{43}; struct D { int a = x; }; return D{}; }
int h(int x) { return decltype(build()){}.a; }

// Namespace scope: the uses are unsupported, and also the initializer of the
// <<thread_local>> declaration.
thread_local auto [tx] = One{1};
auto [gx] = One{2};
int *t_addr() { return &tx; }
int *g_addr() { return &gx; }

// Clang makes a variable for each binding of a tuple-like type. With static
// storage duration at namespace scope, it is an ordinary global variable.
thread_local auto [tt, tu] = Tup{1, 2};
auto [gt, gu] = Tup{3, 4};
int *tt_addr() { return &tt; }
int *gt_addr() { return &gt; }

// Automatic storage duration: supported, as before.
int a_value() { auto [x, y] = Pair{0, 0}; return ++x; }
int a_ref(Pair& p) { auto& [x, y] = p; return ++x; }
int a_tuple() { auto [x, y] = Tup{0, 0}; return ++x; }
int a_if() { if (auto [x, y] = Pair{1, 2}; x < y) return x; return 0; }
