# functions.sh <pattern>: the functions whose AST has the pattern, with the
# number of lines that have it
awk -v pattern="$1" '
  function flush() { if (f != "" && count) print f, count; count = 0 }
  function quoted(s) { sub(/^[^"]*"/, "", s); sub(/".*/, "", s); return s }
  /Definition n[0-9]+ : name := / { name[$3] = quoted($0) }
  /^    \(D/ { flush(); f = "" }
  /^    \(Dfunction / || /^    \(Dmethod / { f = $2 in name ? name[$2] : quoted($0) }
  index($0, pattern) { ++count }
  END { flush() }'
