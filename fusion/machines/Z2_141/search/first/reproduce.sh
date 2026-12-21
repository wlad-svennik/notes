#!/bin/sh
set -eu
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
g++ -O3 -std=c++20 -march=native -DWORD_LIMIT=220 ../../../../search/fast.cpp -o "$work/search"
cat o7recs > "$work/seeds"
cp ../../options.txt ../first.layout "$work"
cd "$work"
./search seeds 7102 120 0 < options.txt > emitted 2> search.log
grep -Fqx -f first.layout emitted
tail -n6 search.log
echo "Reproduced the selected wiring."
