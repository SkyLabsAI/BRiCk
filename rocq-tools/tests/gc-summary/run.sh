#!/bin/bash
set -euo pipefail

# Exercise the real wrapper and extraction without hardware perf permissions.
WRAPPER="$PWD/$1"
GLOBFS="$PWD/$2"
EXTRACT="$PWD/$3"
mkdir scratch
cd scratch
mkdir src
cat > rocq <<'EOF'
#!/bin/sh
# Arguments: compile -profile PROFILE SOURCE.v
cp "$PROFILE" "$3"
touch "${4%.v}.glob"
EOF
chmod +x rocq
ROCQ="$PWD/rocq"
cat > profile.json <<'EOF'
{"traceEvents":[
  {"ph":"B","name":"process","ts":10},
  {"ph":"B","name":"command","args":{"line":1,"cmd":"Chars 0 - 1 \".\" "}},
  {"ph":"E","name":"command","args":{"instr":20,"major_collect":999,"minor_collect":999}},
  {"ph":"E","name":"process","ts":30,"args":{"instr":100,"major_words":"40 w","minor_words":"60 w","major_collect":7,"minor_collect":11}}
]}
EOF
export PROFILE="$PWD/profile.json"
touch src/new.v
"$WRAPPER" "$ROCQ" compile src/new.v
# GC data survives using only the embedded glob, as with a cache hit.
"$GLOBFS" extract src/new.glob
test "$(cat src/new.glob.gc.csvline)" = '7,11'
test "$(cat src/new.glob.perf.csvline)" = '100,20,40,60'

# Explicit zeros remain zeros; an absent field is blank, not zero.
sed 's/"major_collect":7,"minor_collect":11/"minor_collect":0/' profile.json > partial.json
PROFILE="$PWD/partial.json" "$WRAPPER" "$ROCQ" compile src/partial.v
touch src/partial.v
"$GLOBFS" extract src/partial.glob
test "$(cat src/partial.glob.gc.csvline)" = ',0'

# Profiles without collection fields remain usable.
sed 's/,"major_collect":7,"minor_collect":11//' profile.json > old-profile.json
PROFILE="$PWD/old-profile.json" "$WRAPPER" "$ROCQ" compile src/old-profile.v
touch src/old-profile.v
"$GLOBFS" extract src/old-profile.glob
test "$(cat src/old-profile.glob.gc.csvline)" = ','

# Collection data is still saved when hardware instructions are unavailable.
sed 's/"instr":100,//' profile.json > no-instr.json
PROFILE="$PWD/no-instr.json" "$WRAPPER" "$ROCQ" compile src/no-instr.v
touch src/no-instr.v
"$GLOBFS" extract src/no-instr.glob
test "$(cat src/no-instr.glob.gc.csvline)" = '7,11'
test ! -f src/no-instr.glob.perf.csvline

# Old cached globs have perf entries but no embedded GC entry at all.
touch src/legacy.glob src/legacy.v
printf '100,20,40,60\n' > src/legacy.glob.perf.csvline
cp src/new.glob.perf.json src/legacy.glob.perf.json
bash "$EXTRACT" src output
cat > expected-gc.csv <<'EOF'
File,Major collections,Minor collections
legacy.v,,
new.v,7,11
no-instr.v,7,11
old-profile.v,,
partial.v,,0
EOF
diff -u expected-gc.csv output/gc_summary.csv
cat > expected-perf.csv <<'EOF'
File,instructions,time (μs),Major heap words,Minor heap words
legacy.v,100,20,40,60
new.v,100,20,40,60
old-profile.v,100,20,40,60
partial.v,100,20,40,60
EOF
diff -u expected-perf.csv output/perf_summary.csv

# A later base build may restore an old cached glob to the same build path.
# No extracted GC sidecar from the job build may survive to contaminate it.
test ! -f src/new.glob.gc.csvline
cp src/legacy.glob src/new.glob
"$GLOBFS" extract src/new.glob
cp output/new.json src/new.glob.perf.json
bash "$EXTRACT" src output-base
grep -qx 'new.v,,' output-base/gc_summary.csv

# Missing and malformed counters must not be conflated.
sed 's/"major_collect":7/"major_collect":-1/' profile.json > negative.json
if PROFILE="$PWD/negative.json" "$WRAPPER" "$ROCQ" compile src/negative.v > /dev/null 2> error.txt; then
  echo 'negative GC count unexpectedly accepted' >&2
  exit 1
fi
grep -q 'negative GC collection count' error.txt
sed 's/"major_collect":7/"major_collect":true/' profile.json > invalid.json
if PROFILE="$PWD/invalid.json" "$WRAPPER" "$ROCQ" compile src/invalid.v > /dev/null 2> error.txt; then
  echo 'ill-typed GC count unexpectedly accepted' >&2
  exit 1
fi
grep -q 'cannot extract the GC data' error.txt
