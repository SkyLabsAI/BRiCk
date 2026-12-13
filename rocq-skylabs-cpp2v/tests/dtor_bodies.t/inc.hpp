// Destructors the header never uses. With elaboration ([--elaborate]), cpp2v defines them and
// prints them as [Some Defaulted]. Without elaboration (the default),
// clang does not define them, so cpp2v prints no body for the non-trivial
// ones (nothing checked their definitions) and [Some Defaulted] for the
// trivial one (clang never defines a trivial destructor).
struct M { ~M(); };                 // non-trivial, declared only
struct A { M m; };                  // implicit destructor, non-trivial member
struct B { M m; ~B() = default; };  // explicitly defaulted destructor
struct T { int x; };                // trivial implicit destructor
