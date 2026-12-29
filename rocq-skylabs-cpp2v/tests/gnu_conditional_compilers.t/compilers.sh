# Compile the two files with Clang, and with GCC if version 13 or later is
# installed. Older versions copy a class prvalue without its copy constructor.
for c in clang++ g++; do
  command -v "$c" > /dev/null || continue
  [ "$c" = clang++ ] || [ "$("$c" -dumpversion | cut -d. -f1)" -ge 13 ] || continue
  "$c" -std=c++20 -w -fsyntax-only test.cpp || echo "test.cpp: $c failed"
  "$c" -std=c++20 -w eval.cpp -o "eval-$c" && "./eval-$c" || echo "eval.cpp: $c failed"
done
