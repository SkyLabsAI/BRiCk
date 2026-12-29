The GNU operator `a ?: b` has a different meaning in Clang and GCC for some
operands. cpp2v prints it as [Eunsupported] for these operands. [test.cpp] has
the types and value categories, and [eval.cpp] has the number of evaluations,
copies and moves. The test uses GCC only if version 13 or later is installed.

  $ sh compilers.sh
  $ cpp2v -o test_cpp.v test.cpp -- -std=c++20 -Wno-everything 2> /dev/null
  $ cpp2v -o eval_cpp.v eval.cpp -- -std=c++20 -Wno-everything 2> /dev/null

The functions with unsupported conditionals, and their number:

  $ sh functions.sh BinaryConditionalOperator < test_cpp.v
  differ_bool 1
  differ_bool_call 1
  differ_char 1
  differ_short 1
  differ_enum 1
  differ_conversion 1
  differ_const 1
  differ_const_first 1
  differ_const_pointer 1
  differ_array 1
  differ_base 1
  differ_nullptr 1
  differ_class_const 2
  differ_class_conversion 2
  differ_volatile 1
  differ_bitfield 3
  differ_class_pointer 1
  differ_class_index 1
  differ_class_arrow 1
  differ_class_pure 1
  differ_class_binding 1
  differ_volatile_unused 1

The functions with [Eif2]. All conditionals of [eval.cpp] are supported:

  $ sh functions.sh '(Eif2 ' < test_cpp.v
  same_lvalue 1
  same_const_lvalue 1
  same_xvalue 1
  same_prvalue 1
  same_call 1
  same_wider 1
  same_double 1
  same_promotion 2
  same_string 1
  same_pointers 2
  same_class 3
  self 2
  same_class_base 2
  same_class_const 1
  same_nullptr 2
  same_class_call 2
  same_class_member 2
  same_nested 3
  $ grep -c Eunsupported eval_cpp.v
  0
  [1]

The value of [sizeof] and [noexcept] can depend on the type of an unsupported
operand, so they are unsupported too:

  $ sh functions.sh UnaryExprOrTypeTrait < test_cpp.v
  differ_sizeof 1
  $ sh functions.sh CXXNoexceptExpr < test_cpp.v
  differ_noexcept 1
  differ_noexcept_default_arg 1
  differ_noexcept_default_init 1
  differ_noexcept_array 1
