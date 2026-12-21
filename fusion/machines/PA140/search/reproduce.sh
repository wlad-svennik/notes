#!/bin/sh
set -eu
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
g++ -O3 -std=c++20 -march=native -DWORD_LIMIT=220 ../../../search/wire.cpp -o "$work/wire"
"$work/wire" 47 < tree > "$work/layout" 2> "$work/trace"
cmp ../selected.layout "$work/layout"
cat "$work/trace"
echo "Reproduced the decoder by matching and rewiring the selected tree."
