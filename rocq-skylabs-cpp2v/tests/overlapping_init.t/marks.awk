# Counts the nodes [Eoverlapping_init] for each name of <<test.cpp>>, in the output of
# <<cpp2v --no-sharing>>. The name of a definition is on its first line, which
# has four spaces before [Dfunction], [Dconstructor], [Dstruct] or another command.
/^    \(D[a-z_]* / {
    name = "-"
    if (match($0, /"(marked|plain)_[a-z_]*"/))
        name = substr($0, RSTART + 1, RLENGTH - 2)
}
{
    n = gsub(/\(Eoverlapping_init/, "")
    if (name == "-") other += n; else count[name] += n
}
END {
    for (k in count) {
        want = k ~ /^marked/
        if ((count[k] > 0) != want) print "wrong: " k ": " count[k]
        total[want]++
    }
    print total[1] " marked, " total[0] " plain, " other + 0 " other nodes"
}
