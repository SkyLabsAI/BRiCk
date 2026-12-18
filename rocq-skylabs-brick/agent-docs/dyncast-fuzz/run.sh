#!/bin/bash
# Usage (in the container): run.sh SEED N
set -e
cd "$(dirname "$0")"
python3 gen.py $1 $2 .
clang++ -std=c++20 -O1 -w -o h$1.clang h$1.cpp
g++ -std=c++20 -O1 -w -o h$1.gcc h$1.cpp
./h$1.clang > h$1.clang.out
./h$1.gcc > h$1.gcc.out
clang++ -stdlib=libc++ -std=c++20 -O1 -w -o h$1.libcxx h$1.cpp
./h$1.libcxx > h$1.libcxx.out
rm -f h$1.clang h$1.gcc h$1.libcxx
python3 mkcheck.py $1 > h$1.v.part
