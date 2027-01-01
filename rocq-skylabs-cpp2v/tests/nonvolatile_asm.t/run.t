cpp2v refuses assembly blocks that are not volatile (SkyLabsAI/BRiCk#800), except
with the option --assume-movable-asm: see [refuseNonVolatileBlocks] in AsmAnalysis.hpp.

  $ run() {
  >   if cpp2v -o out.v "$@" -std=c++20 -w 2> err; then echo accepted
  >   else sed 's/ <Spelling=[^>]*>//' err | grep -o '[a-z]*\.[a-z]*:[0-9:]* error: .*'; fi
  > }

  $ run accepted.cpp --
  accepted
  $ for i in $(seq 1 8); do echo "$i: $(run refused.cpp -- -DCASE=$i)"; done
  1: refused.cpp:6:22: error: cpp2v does not support this assembly block, because it is not volatile: GCC can execute it where the program does not. Make it volatile, or use --assume-movable-asm (SkyLabsAI/BRiCk#800)
  2: system.h:101:75: error: cpp2v does not support this assembly block, because it is not volatile: GCC can execute it where the program does not. Make it volatile, or use --assume-movable-asm (SkyLabsAI/BRiCk#800)
  3: refused.cpp:13:37: error: cpp2v does not support this assembly block, because it is not volatile: GCC can execute it where the program does not. Make it volatile, or use --assume-movable-asm (SkyLabsAI/BRiCk#800)
  4: refused.cpp:16:28: error: cpp2v does not support this assembly block, because it is not volatile: GCC can execute it where the program does not. Make it volatile, or use --assume-movable-asm (SkyLabsAI/BRiCk#800)
  5: refused.cpp:18:52: error: cpp2v does not support this assembly block, because it is not volatile: GCC can execute it where the program does not. Make it volatile, or use --assume-movable-asm (SkyLabsAI/BRiCk#800)
  6: refused.cpp:21:52: error: cpp2v does not support this assembly block, because it is not volatile: GCC can execute it where the program does not. Make it volatile, or use --assume-movable-asm (SkyLabsAI/BRiCk#800)
  7: refused.cpp:24:37: error: cpp2v does not support this assembly block, because it is not volatile: GCC can execute it where the program does not. Make it volatile, or use --assume-movable-asm (SkyLabsAI/BRiCk#800)
  8: refused.cpp:26:29: error: cpp2v does not support this assembly block, because it is not volatile: GCC can execute it where the program does not. Make it volatile, or use --assume-movable-asm (SkyLabsAI/BRiCk#800)
  $ for i in $(seq 1 8); do echo "$i: $(run refused.cpp --assume-movable-asm -- -DCASE=$i)"; done
  1: accepted
  2: accepted
  3: accepted
  4: accepted
  5: accepted
  6: accepted
  7: accepted
  8: accepted
