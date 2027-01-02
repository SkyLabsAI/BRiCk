# The strings of an assembly block can be constant expressions from clang 21.
# Check that the four blocks with a dependent string print as [Sunsupported],
# and that the other block prints as [Sasm]; before clang 21 there is nothing to
# check.
version=$(cpp2v --version | sed -n 's/.*LLVM version \([0-9]*\).*/\1/p')
if [ -n "$version" ] && [ "$version" -lt 21 ]; then
  echo "dependent asm strings: ok"
  exit 0
fi
mkdir -p asm_dependent
cpp2v -o asm_dependent/source_cpp.v \
  asm_dependent.cpp -- -std=c++20 > asm_dependent/cpp2v.log 2>&1
rc=$?
out=$(cat asm_dependent/source_cpp.v | tr '\n' ' ' | tr -s ' ')
bad=$(echo "$out" | grep -o 'Sunsupported "asm with a dependent string"' | wc -l | tr -d ' ')
good=$(echo "$out" | grep -oF 'Sasm "nop" true (("r", (Ecast Cl2r (Evar "x" Tint))) :: nil)(nil)("cc" :: nil)' | wc -l | tr -d ' ')
if [ "$rc" = 0 ] && [ "$bad" = 4 ] && [ "$good" = 1 ]; then
  echo "dependent asm strings: ok"
else
  echo "exit code: $rc, unsupported: $bad, Sasm: $good"
  cat asm_dependent/cpp2v.log
fi
