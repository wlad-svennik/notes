#!/bin/sh
set -eu
cd "$(dirname "$0")"
dir=$(pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
"${CXX:-g++}" -std=c++20 -O3 -march=native -DWORD_LIMIT=286 search.cpp -o "$tmp/search"
(cd "$tmp" && ./search "$dir/seeds.tree" 71 60 0 <"$dir/variants.txt" >found.layout)
test -s "$tmp/found.layout"
cmp "$tmp/found.layout" ../decoder/selected.layout
echo 'Reproduced selected.layout byte for byte.'
(cd ../decoder && python3 -B replay.py)
