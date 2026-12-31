In C++, GCC evaluates the bound of a variable-length array also if C++ and
Clang do not evaluate it (SkyLabsAI/BRiCk#793, see [syntax/vla.v]). cpp2v prints
a check for the bounds in the source of a function: see vla_unevaluated.v in
rocq-skylabs-brick/tests. This is not sufficient in two cases, and cpp2v refuses
the program.

  $ refused() {
  >   if cpp2v -o out.v "$@" 2> err; then echo accepted
  >   else sed 's/ <Spelling=[^>]*>//' err | grep -o '[a-z]*\.cpp:[0-9:]* .*cpp2v does not.*'; fi
  > }

The AST does not have the arguments of all attributes. Thus cpp2v refuses an
array bound in an attribute, if it is not a decimal literal.

  $ for i in $(seq 0 12); do echo "$i: $(refused attribute.cpp -- -std=c++20 -w -DCASE=$i)"; done
  0: accepted
  1: attribute.cpp:10:72: error: cpp2v does not support an array bound in an attribute: GCC can evaluate it, and the AST of Clang does not show it (SkyLabsAI/BRiCk#793)
  2: attribute.cpp:12:56: error: cpp2v does not support an array bound in an attribute: GCC can evaluate it, and the AST of Clang does not show it (SkyLabsAI/BRiCk#793)
  3: attribute.cpp:14:49: error: cpp2v does not support an array bound in an attribute: GCC can evaluate it, and the AST of Clang does not show it (SkyLabsAI/BRiCk#793)
  4: attribute.cpp:16:54: error: cpp2v does not support an array bound in an attribute: GCC can evaluate it, and the AST of Clang does not show it (SkyLabsAI/BRiCk#793)
  5: attribute.cpp:18:43: error: cpp2v does not support an array bound in an attribute: GCC can evaluate it, and the AST of Clang does not show it (SkyLabsAI/BRiCk#793)
  6: attribute.cpp:20:61: error: cpp2v does not support an array bound in an attribute: GCC can evaluate it, and the AST of Clang does not show it (SkyLabsAI/BRiCk#793)
  7: attribute.cpp:22:59: error: cpp2v does not support an array bound in an attribute: GCC can evaluate it, and the AST of Clang does not show it (SkyLabsAI/BRiCk#793)
  8: attribute.cpp:24:29: error: cpp2v does not support an array bound in an attribute: GCC can evaluate it, and the AST of Clang does not show it (SkyLabsAI/BRiCk#793)
  9: attribute.cpp:26:39: error: cpp2v does not support an array bound in an attribute: GCC can evaluate it, and the AST of Clang does not show it (SkyLabsAI/BRiCk#793)
  10: attribute.cpp:28:34: error: cpp2v does not support an array bound in an attribute: GCC can evaluate it, and the AST of Clang does not show it (SkyLabsAI/BRiCk#793)
  11: attribute.cpp:30:49: error: cpp2v does not support an array bound in an attribute: GCC can evaluate it, and the AST of Clang does not show it (SkyLabsAI/BRiCk#793)
  12: attribute.cpp:32:72: error: cpp2v does not support an array bound in an attribute: GCC can evaluate it, and the AST of Clang does not show it (SkyLabsAI/BRiCk#793)

If a constexpr function has a bound with a side effect, GCC and Clang can compute
different constants, and the AST has the constant of Clang.

  $ for i in $(seq 1 10); do echo "$i: $(refused constexpr.cpp -- -std=c++20 -w -DCASE=$i)"; done
  1: constexpr.cpp:4:44 (UnaryOperator): error: cpp2v does not support an array bound with a side effect in a constexpr function: GCC and Clang can compute different constants (SkyLabsAI/BRiCk#793)
  2: constexpr.cpp:6:34 (UnaryOperator): error: cpp2v does not support an array bound with a side effect in a constexpr function: GCC and Clang can compute different constants (SkyLabsAI/BRiCk#793)
  3: constexpr.cpp:8:59 (UnaryOperator): error: cpp2v does not support an array bound with a side effect in a constexpr function: GCC and Clang can compute different constants (SkyLabsAI/BRiCk#793)
  4: constexpr.cpp:10:50 (UnaryOperator): error: cpp2v does not support an array bound with a side effect in a constexpr function: GCC and Clang can compute different constants (SkyLabsAI/BRiCk#793)
  5: constexpr.cpp:12:51 (UnaryOperator): error: cpp2v does not support an array bound with a side effect in a constexpr function: GCC and Clang can compute different constants (SkyLabsAI/BRiCk#793)
  6: constexpr.cpp:17:46 (UnaryOperator): error: cpp2v does not support an array bound with a side effect in a constexpr function: GCC and Clang can compute different constants (SkyLabsAI/BRiCk#793)
  7: constexpr.cpp:23:40 (UnaryOperator): error: cpp2v does not support an array bound with a side effect in a constexpr function: GCC and Clang can compute different constants (SkyLabsAI/BRiCk#793)
  8: constexpr.cpp:28:44 (CallExpr): error: cpp2v does not support an array bound with a side effect in a constexpr function: GCC and Clang can compute different constants (SkyLabsAI/BRiCk#793)
  9: constexpr.cpp:30:56 (UnaryOperator): error: cpp2v does not support an array bound with a side effect in a constexpr function: GCC and Clang can compute different constants (SkyLabsAI/BRiCk#793)
  10: constexpr.cpp:33:41 (UnaryOperator): error: cpp2v does not support an array bound with a side effect in a constexpr function: GCC and Clang can compute different constants (SkyLabsAI/BRiCk#793)
  $ echo "11: $(refused constexpr.cpp -- -std=c++23 -w -DCASE=11)"
  11: constexpr.cpp:36:32 (UnaryOperator): error: cpp2v does not support an array bound with a side effect in a constexpr function: GCC and Clang can compute different constants (SkyLabsAI/BRiCk#793)

Other attributes, functions and bounds are accepted.

  $ cpp2v -o accepted.v accepted.cpp -- -std=c++20 -w
  $ cpp2v -o accepted.v accepted.cpp -- -std=c++23 -w
