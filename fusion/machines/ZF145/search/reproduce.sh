#!/bin/sh
set -eu
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
g++ -O3 -std=c++20 -march=native -DWORD_LIMIT=220 ../../../search/wire145.cpp -o "$work/wire"
"$work/wire" 52 <tree >"$work/selected.layout"
cmp "$work/selected.layout" ../selected.layout
echo "Reproduced the 51 decoder states and comparison state from the tree."
