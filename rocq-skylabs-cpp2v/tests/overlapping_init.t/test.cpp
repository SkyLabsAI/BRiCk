// When a class prvalue initializes a base class subobject, a
// <<[[no_unique_address]]>> member, or the object in a delegating constructor,
// Clang and GCC 12 to 15 can make different copies of the class (CWG 2403).
// cpp2v prints [Eoverlapping_init] around such a prvalue.
//
// The functions, constructors and classes with <<marked>> in the name have at
// least one mark, and those with <<plain>> have none.
struct Full { int x; Full(int); Full(const Full &); ~Full(); };
struct Padded { int x; char y; Padded(int); Padded(const Padded &); ~Padded(); };
struct Empty { Empty(int); Empty(const Empty &); ~Empty(); };
// GCC selects the constructor template for a prvalue of the class.
struct Greedy { int x; Greedy(int); Greedy(const Greedy &); template <class T> Greedy(T &&); ~Greedy(); };
// The move constructor is better than the template.
struct Moved { int x; Moved(int); Moved(Moved &&); template <class T> Moved(T &&); ~Moved(); };
// No constructor accepts a prvalue of the class: only the conversion to [Ref].
struct Old; struct Ref { Old &o; };
struct Old { int x; Old(int); Old(Old &); Old(Ref); operator Ref(); ~Old(); };

Full full(); Padded padded(); Empty empty();
struct Conv { operator Padded() const; operator Full() const; };
struct Derived : Full { Derived(); };
// The size without the virtual base is smaller, so other objects can use the rest.
struct Virtual : virtual Derived { Virtual(int); Virtual(const Virtual &); ~Virtual(); };
Virtual with_vbase(); const Moved const_moved();

// [[no_unique_address]] members: a call, if the class can share its storage.
struct marked_call { [[no_unique_address]] Padded s; marked_call() : s(padded()) {} };
struct marked_call_brace { [[no_unique_address]] Empty s; marked_call_brace() : s{empty()} {} };
struct marked_paren { [[no_unique_address]] Padded s; marked_paren() : s((padded())) {} };
struct marked_comma { [[no_unique_address]] Padded s; marked_comma() : s(((void)0, padded())) {} };
struct marked_cond { [[no_unique_address]] Padded s; marked_cond(bool b) : s(b ? Padded(1) : padded()) {} };
struct marked_cast { [[no_unique_address]] Padded s; marked_cast() : s(static_cast<Padded>(padded())) {} };
struct marked_conv { [[no_unique_address]] Padded s; marked_conv() : s(Conv()) {} };
struct marked_vbase_size { [[no_unique_address]] Virtual s; marked_vbase_size() : s(with_vbase()) {} };
struct marked_default { [[no_unique_address]] Padded s = padded(); marked_default() {} };
// GCC 12 to 15 stop with an internal error for this constructor.
struct marked_const { [[no_unique_address]] const Padded s; marked_const() : s(padded()) {} };
union marked_union { [[no_unique_address]] Padded s; int z; marked_union() : s(padded()) {} ~marked_union() {} };
struct marked_anon { union { [[no_unique_address]] Padded s; int z; }; marked_anon() : s(padded()) {} ~marked_anon() {} };
struct plain_full { [[no_unique_address]] Full s; plain_full() : s(full()) {} };
struct plain_no_call { [[no_unique_address]] Padded s; plain_no_call() : s(Padded(7)) {} };
struct plain_args { [[no_unique_address]] Padded s; plain_args() : s(7) {} };
struct plain_copy { [[no_unique_address]] Padded s; plain_copy(const Padded &p) : s(p) {} };
struct plain_move { [[no_unique_address]] Padded s; plain_move() : s(static_cast<Padded &&>(padded())) {} };
struct plain_member { Padded s; plain_member() : s(padded()) {} };
struct plain_array { [[no_unique_address]] Padded s[2]; plain_array() : s{padded(), padded()} {} };

// [[no_unique_address]] members: each prvalue, if GCC does not select a copy or
// move constructor for it.
struct marked_greedy { [[no_unique_address]] Greedy s; marked_greedy() : s(Greedy(7)) {} };
// The move constructor does not accept a const prvalue.
struct marked_const_moved { [[no_unique_address]] Moved s; marked_const_moved() : s(const_moved()) {} };
struct marked_old { [[no_unique_address]] Old s; marked_old() : s(Old(7)) {} };
struct plain_greedy_args { [[no_unique_address]] Greedy s; plain_greedy_args() : s(7) {} };
struct plain_moved { [[no_unique_address]] Moved s; plain_moved() : s(Moved(7)) {} };

// Base classes and delegating constructors: Clang makes a copy, and GCC makes
// one only for a call if the class can share its storage.
struct marked_base : Full { marked_base() : Full(full()) {} };
struct marked_base_no_call : Padded { marked_base_no_call() : Padded(Padded(7)) {} };
struct marked_vbase : virtual Full { marked_vbase() : Full(Full(7)) {} };
struct marked_delegate { int x; char y; marked_delegate(const marked_delegate &); marked_delegate(int);
  marked_delegate() : marked_delegate(marked_delegate(7)) {} ~marked_delegate(); };
// The braces do not change the copy.
struct marked_braces : Full { marked_braces() : Full({Full(7)}) {} };
struct marked_member_braces { [[no_unique_address]] Full s; marked_member_braces() : s({Full(7)}) {} };
// GCC 12 makes no copy in the next two classes.
struct marked_delegate_greedy { int x; marked_delegate_greedy(int); template <class T> marked_delegate_greedy(T &&);
  marked_delegate_greedy() : marked_delegate_greedy(marked_delegate_greedy(7)) {} ~marked_delegate_greedy(); };
struct marked_delegate_call { int x; char y; marked_delegate_call(const marked_delegate_call &);
  static marked_delegate_call make(); marked_delegate_call() : marked_delegate_call(make()) {} ~marked_delegate_call(); };
struct plain_base : Padded { plain_base() : Padded(padded()) {} };
struct plain_base_args : Full { plain_base_args() : Full(7) {} };
struct plain_base_copy : Full { plain_base_copy(const plain_base_copy &o) : Full(o) {} };
struct plain_base_derived : Full { plain_base_derived() : Full(Derived()) {} };
struct plain_base_move : Full { plain_base_move() : Full(static_cast<Full &&>(full())) {} };
// The copy is trivial, and no code gets the address of the temporary.
struct plain_bit_cast { int x; plain_bit_cast() = default; plain_bit_cast(int i) : plain_bit_cast{__builtin_bit_cast(plain_bit_cast, i)} {} };
struct plain_base_greedy : Greedy { plain_base_greedy() : Greedy(Greedy(7)) {} };

// Aggregates.
struct AMember { [[no_unique_address]] Padded s; int z; };
struct AGreedy { [[no_unique_address]] Greedy s; int z; };
struct ABase : Full { int z; };
struct ABaseGreedy : Greedy { int z; };
struct Constant { constexpr Constant() {} Constant(const Constant &); };
struct AConstant : Constant { int z; };
struct APadded : Padded { int z; };
// This class has a mark, in its default member initializer.
struct ADefault { [[no_unique_address]] Padded s = padded(); int z; };
void marked_aggregate() { AMember a{padded(), 1}; }
void marked_aggregate_implicit() { AGreedy a{7, 1}; }
// GCC first makes a prvalue from the object.
void marked_aggregate_object(const Greedy &g) { AGreedy a{g, 1}; }
void marked_aggregate_base_object(Greedy &g) { ABaseGreedy a{g, 1}; }
void marked_aggregate_base() { ABase a{full(), 1}; }
void marked_aggregate_base_conv() { APadded a{Conv(), 1}; }
void marked_aggregate_default() { ADefault a{.z = 1}; }
void marked_aggregate_new() { new ABase{Full(7), 1}; }
AMember marked_aggregate_return() { return {padded(), 1}; }
void plain_aggregate() { AMember a{Padded(7), 1}; }
void plain_aggregate_implicit() { AMember a{7, 1}; }
void plain_aggregate_greedy() { AGreedy a{{7}, 1}; }
void plain_aggregate_base() { ABase a{{7}, 1}; }
void plain_aggregate_object(const Padded &p) { AMember a{p, 1}; }
// GCC makes no copy if it computes the value of a call.
constexpr Constant constant() { return Constant(); }
void marked_aggregate_base_constexpr() { AConstant a{constant(), 1}; }

// Other objects.
void plain_variable() { Padded p = padded(); }
Padded plain_return() { return padded(); }
void plain_lambda() { auto l = [s = padded()] { (void)s; }; }
template <class... T> struct Overloaded : T... { using T::operator()...; };
template <class... T> Overloaded(T...) -> Overloaded<T...>;
void plain_overloaded(int k) { Overloaded o{[](int) {}, [k](char) {}}; }
void marked_overloaded(const Full &f) { Overloaded o{[f](int) {}, [](char) {}}; }
// The copy is trivial, but the constructor gets the address of the temporary.
struct Self { Self *self; Self(int) : self(this) {} };
void marked_overloaded_self() { Overloaded o{[s = Self(1)](int) {}, [](char) {}}; }
