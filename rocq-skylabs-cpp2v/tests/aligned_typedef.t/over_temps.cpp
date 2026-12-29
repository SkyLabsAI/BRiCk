// Temporaries of typedefs that raise the alignment. A reference to such a type
// gives a proof the alignment of the type, but the compilers can use less.
typedef int I64 __attribute__((aligned(64)));
struct alignas(32) S { char x; };
typedef S O __attribute__((aligned(64)));
I64 make_int();
O make();
void lowI64(const I64 &);
void lowInt(const int &);
void lowO(const O &);
void lowS(const S &);

// A cast of the temporary checks the alignment of the reference, also where Clang
// and GCC use the alignment of the typedef.
void i_brace() { lowI64(I64{5}); }
void i_call() { lowI64(make_int()); }
void o_brace() { lowO(O{1}); }
void o_call() { lowO(make()); }

// One of the compilers uses less.
void i_cast() { lowI64(I64(5)); }
void i_literal() { lowI64(5); }
void o_cast() { lowO(static_cast<O>(S{1})); }
void o_mixed(bool b) { lowO(b ? O{1} : S{2}); }
void o_copy(S &s) { lowO(O(s)); }
void i_ref_cast() { lowI64(static_cast<const int &>(make_int())); }

// One check is sufficient.
void i_natural_call() { lowInt(make_int()); }
void i_natural_ref() { lowInt(I64(5)); }
void o_natural_ref() { lowS(static_cast<O>(S{1})); }

// The type of a template parameter can have another alignment than the argument.
template <const I64 &R> void i_parameter() { lowI64(R); }
extern int plain;
template void i_parameter<plain>();
