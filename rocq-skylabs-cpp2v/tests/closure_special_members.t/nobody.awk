# Print the names of the constructors and destructors without a body.
FNR == NR {
  if ($1 == "(Dconstructor" || $1 == "(Ddestructor") { k = $2; next }
  if (k != "" && $NF ~ /None\)\)$/) nobody[k] = 1
  k = ""; next
}
$1 == "#[local]" && $2 == "Definition" && ($3 in nobody) { print }
