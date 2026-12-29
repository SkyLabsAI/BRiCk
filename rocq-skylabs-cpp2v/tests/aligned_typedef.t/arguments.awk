# Prints the casts and the temporaries in the argument of the call in each
# function whose name starts with i_ or o_, for a cpp2v output with one space
# between words. The full form is in over_aligned_temporaries.v in
# rocq-skylabs-brick/tests.
BEGIN { RS = "[(]Dfunction " }
match($0, /"_Z[0-9]+[io]_[a-z_]+/) {
    name = substr($0, RSTART, RLENGTH)
    sub(/"_Z[0-9]+/, "", name)
    sub(/(v|b|R1S)$/, "", name)
    rest = $0
    sub(/.*Tvoid [(]t[0-9]+ :: nil[)][)][)][)] /, "", rest)
    out = ""
    while (match(rest, /Ecast [(]Cnoop [(](Tref [(])?Qconst ([(]Trealigned [0-9]+ [A-Za-z0-9]+[)]|[A-Za-z0-9]+)|Ematerialize_temp/)) {
        node = substr(rest, RSTART, RLENGTH)
        rest = substr(rest, RSTART + RLENGTH)
        sub(/Ecast [(]Cnoop [(]/, "cast to ", node)
        sub(/Tref [(]/, "reference to ", node)
        sub(/Qconst /, "", node)
        gsub(/[()]/, "", node)
        out = out (out == "" ? " " : ", ") node
    }
    print name ":" out
}
