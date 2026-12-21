#!/bin/sh
set -eu
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
g++ -O3 -std=c++20 -march=native -DWORD_LIMIT=220 ../../../search/select.cpp -o "$work/select"
cp ../options.txt tree first.layout "$work/"
cd "$work"
TARGET=47 ./select first.layout 84208 590 0 < options.txt > emitted 2> progress
cut -d' ' -f1-2 cap84208 > trees
grep -Fqx -f tree trees
echo "Rediscovered the selected tree among $(wc -l < trees) proposals."
