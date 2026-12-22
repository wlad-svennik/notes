#!/bin/sh
set -eu
cd "$(dirname "$0")"
here=$(pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
compile_search() {
    g++ -O3 -std=c++20 -march=native -DWORD_LIMIT=425 "$here/$1.cpp" -o "$tmp/$1"
}
cd "$tmp"
unset FIRST HEADER LEFT
export LEFT=1
export TARGET=57
compile_search wire
./wire 57 12 <"$here/tree" > layouts
grep -Fx -f "$here/layout.txt" layouts > selected
cmp selected "$here/layout.txt"
echo "Matched the selected 57-state decoder, including reset and comparison."
if [ "${1:-}" = --rediscover ]; then
    compile_search search
    ./search "$here/seeds" 40100 440 0 < "$here/options" > discoveries
    grep -F -f "$here/tree" cap40100 > found
    ./wire 57 12 < found > final
    grep -Fqx -f "$here/layout.txt" final
    echo "Rediscovered the selected layout."
fi
