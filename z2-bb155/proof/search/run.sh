#!/bin/sh
set -eu
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
"${CXX:-g++}" -std=c++20 -O3 search.cpp -o "$tmp/search"
"$tmp/search" seed.tree <../decoder/options.txt >"$tmp/found.layout"
test -s "$tmp/found.layout"
cmp "$tmp/found.layout" ../decoder/selected.layout
echo 'Reproduced selected.layout byte for byte.'
(cd ../decoder && python3 -B replay.py)
