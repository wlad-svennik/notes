#!/bin/sh
set -eu
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
sed 's/constexpr int N=159,/constexpr int N=158,/' physical159.cpp > "$tmp/physical158.cpp"
cp repairs.cpp "$tmp/"
g++ -O3 -std=c++20 -march=native "$tmp/repairs.cpp" -o "$tmp/test"
python3 -B graph.py --trial > "$tmp/trial"
for mode in relay direct; do
    "$tmp/test" "$mode" 0 157 < "$tmp/trial" > "$tmp/$mode"
    diff -u "$mode.log" "$tmp/$mode"
    cat "$tmp/$mode"
done
