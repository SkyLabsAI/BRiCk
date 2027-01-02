GCC and Clang evaluate the bounds of some variable-length arrays differently
(SkyLabsAI/BRiCk#793). The AST does not always show these bounds, so cpp2v refuses
the program: see [checkVlaBounds] in VlaChecks.hpp.

  $ refused() {
  >   if cpp2v -o out.v "$@" 2> err; then echo accepted
  >   else sed 's/ <Spelling=[^>]*>//' err | grep -o '[a-z]*\.cpp:[0-9:]* .*cpp2v does not.*\|[a-z]*\.cpp:[0-9:]* error: cpp2v.*'; fi
  > }

  $ refused accepted.cpp -- -std=c++20 -w
  accepted
  $ for i in $(seq 0 19); do echo "$i: $(refused source.cpp -- -std=c++20 -w -DCASE=$i)"; done
  0: accepted
  1: source.cpp:14:41: error: cpp2v does not support this array bound: GCC and Clang can evaluate it differently (SkyLabsAI/BRiCk#793)
  2: source.cpp:16:35: error: cpp2v does not support this array bound: GCC and Clang can evaluate it differently (SkyLabsAI/BRiCk#793)
  3: source.cpp:18:34: error: cpp2v does not support this array bound: GCC and Clang can evaluate it differently (SkyLabsAI/BRiCk#793)
  4: source.cpp:20:25: error: cpp2v does not support this array bound: GCC and Clang can evaluate it differently (SkyLabsAI/BRiCk#793)
  5: source.cpp:22:26: error: cpp2v does not support this array bound: GCC and Clang can evaluate it differently (SkyLabsAI/BRiCk#793)
  6: source.cpp:24:22: error: cpp2v does not support this array bound: GCC and Clang can evaluate it differently (SkyLabsAI/BRiCk#793)
  7: source.cpp:26:41: error: cpp2v does not support this array bound: GCC and Clang can evaluate it differently (SkyLabsAI/BRiCk#793)
  8: source.cpp:28:28: error: cpp2v does not support this array bound: GCC and Clang can evaluate it differently (SkyLabsAI/BRiCk#793)
  9: source.cpp:31:19: error: cpp2v does not support this array bound: GCC and Clang can evaluate it differently (SkyLabsAI/BRiCk#793)
  10: source.cpp:33:34: error: cpp2v does not support this array bound: GCC and Clang can evaluate it differently (SkyLabsAI/BRiCk#793)
  11: source.cpp:10:53: error: cpp2v does not support this array bound: GCC and Clang can evaluate it differently (SkyLabsAI/BRiCk#793)
  12: source.cpp:59:31: error: cpp2v does not support this array bound: GCC and Clang can evaluate it differently (SkyLabsAI/BRiCk#793)
  13: source.cpp:39:53: error: cpp2v does not support this array bound: GCC and Clang can evaluate it differently (SkyLabsAI/BRiCk#793)
  14: source.cpp:41:38: error: cpp2v does not support this array bound: GCC and Clang can evaluate it differently (SkyLabsAI/BRiCk#793)
  15: source.cpp:43:38: error: cpp2v does not support this array bound: GCC and Clang can evaluate it differently (SkyLabsAI/BRiCk#793)
  16: source.cpp:45:28: error: cpp2v does not support this array bound: GCC and Clang can evaluate it differently (SkyLabsAI/BRiCk#793)
  17: source.cpp:47:38: error: cpp2v does not support this array bound: GCC and Clang can evaluate it differently (SkyLabsAI/BRiCk#793)
  18: source.cpp:49:38: error: cpp2v does not support this array bound: GCC and Clang can evaluate it differently (SkyLabsAI/BRiCk#793)
  19: source.cpp:53:42: error: cpp2v does not support this array bound: GCC and Clang can evaluate it differently (SkyLabsAI/BRiCk#793)

Arguments of attributes. Clang ignores some of these attributes.

  $ for i in $(seq 0 12); do echo "$i: $(refused attribute.cpp -- -std=c++20 -w -DCASE=$i)"; done
  0: accepted
  1: attribute.cpp:10:72: error: cpp2v does not support this array bound: GCC and Clang can evaluate it differently (SkyLabsAI/BRiCk#793)
  2: attribute.cpp:12:56: error: cpp2v does not support this array bound: GCC and Clang can evaluate it differently (SkyLabsAI/BRiCk#793)
  3: attribute.cpp:14:49: error: cpp2v does not support this array bound: GCC and Clang can evaluate it differently (SkyLabsAI/BRiCk#793)
  4: attribute.cpp:16:54: error: cpp2v does not support this array bound: GCC and Clang can evaluate it differently (SkyLabsAI/BRiCk#793)
  5: attribute.cpp:18:43: error: cpp2v does not support this array bound: GCC and Clang can evaluate it differently (SkyLabsAI/BRiCk#793)
  6: attribute.cpp:20:61: error: cpp2v does not support this array bound: GCC and Clang can evaluate it differently (SkyLabsAI/BRiCk#793)
  7: attribute.cpp:22:59: error: cpp2v does not support this array bound: GCC and Clang can evaluate it differently (SkyLabsAI/BRiCk#793)
  8: attribute.cpp:24:29: error: cpp2v does not support this array bound: GCC and Clang can evaluate it differently (SkyLabsAI/BRiCk#793)
  9: accepted
  10: attribute.cpp:28:34: error: cpp2v does not support this array bound: GCC and Clang can evaluate it differently (SkyLabsAI/BRiCk#793)
  11: attribute.cpp:30:49: error: cpp2v does not support this array bound: GCC and Clang can evaluate it differently (SkyLabsAI/BRiCk#793)
  12: attribute.cpp:32:72: error: cpp2v does not support this array bound: GCC and Clang can evaluate it differently (SkyLabsAI/BRiCk#793)

Constant expressions. A declaration in a constexpr function also counts.

  $ for i in $(seq 1 10); do echo "$i: $(refused constexpr.cpp -- -std=c++20 -w -DCASE=$i)"; done
  1: constexpr.cpp:4:44: error: cpp2v does not support this array bound: GCC and Clang can evaluate it differently (SkyLabsAI/BRiCk#793)
  2: constexpr.cpp:6:34: error: cpp2v does not support this array bound: GCC and Clang can evaluate it differently (SkyLabsAI/BRiCk#793)
  3: constexpr.cpp:8:59: error: cpp2v does not support this array bound: GCC and Clang can evaluate it differently (SkyLabsAI/BRiCk#793)
  4: constexpr.cpp:10:50: error: cpp2v does not support this array bound: GCC and Clang can evaluate it differently (SkyLabsAI/BRiCk#793)
  5: constexpr.cpp:12:51: error: cpp2v does not support this array bound: GCC and Clang can evaluate it differently (SkyLabsAI/BRiCk#793)
  6: constexpr.cpp:17:46: error: cpp2v does not support this array bound: GCC and Clang can evaluate it differently (SkyLabsAI/BRiCk#793)
  7: constexpr.cpp:23:40: error: cpp2v does not support this array bound: GCC and Clang can evaluate it differently (SkyLabsAI/BRiCk#793)
  8: constexpr.cpp:28:44: error: cpp2v does not support this array bound: GCC and Clang can evaluate it differently (SkyLabsAI/BRiCk#793)
  9: constexpr.cpp:30:56: error: cpp2v does not support this array bound: GCC and Clang can evaluate it differently (SkyLabsAI/BRiCk#793)
  10: constexpr.cpp:33:41: error: cpp2v does not support this array bound: GCC and Clang can evaluate it differently (SkyLabsAI/BRiCk#793)
  $ refused constexpr.cpp -- -std=c++23 -w -DCASE=11
  constexpr.cpp:36:32: error: cpp2v does not support this array bound: GCC and Clang can evaluate it differently (SkyLabsAI/BRiCk#793)

cpp2v does not see all types of a precompiled header, so it refuses them.

  $ echo 'typedef int V;' > header.hpp
  $ echo 'V v;' > user.cpp
  $ clang++ -std=c++20 -x c++-header header.hpp -o precompiled.pch
  $ cpp2v -o out.v user.cpp -- -std=c++20 -include-pch precompiled.pch 2>&1 | grep -o 'error: cpp2v.*'
  error: cpp2v does not support precompiled headers and modules
  [1]
  $ cpp2v -o out.v user.cpp -- -std=c++20 -include header.hpp
