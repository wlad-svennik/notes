#!/bin/sh
set -eu
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
g++ -O3 -std=c++20 -march=native -DWORD_LIMIT=220 improved.cpp -o "$work/search"
cp paZ ../options.txt ../selected.layout "$work"
cd "$work"
./search paZ 711 555 0 < options.txt > emitted 2> search.log
grep -Fqx -f selected.layout emitted
tail -n6 search.log
echo "Reproduced the selected wiring."
