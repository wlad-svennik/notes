#!/bin/sh
set -eu
cd "$(dirname "$0")"
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
g++ -O3 -std=c++20 -march=native -DWORD_LIMIT=220 improved.cpp -o "$d/search"
cp a154 expswap ../selected.layout "$d/"
cd "$d"
./search a154 8632 1450 0 <expswap >output 2>run.log
grep -Fqx -f selected.layout output
echo 'Exact selected wiring reproduced.'
tail -5 run.log
