#!/bin/sh
set -eu
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
g++ -O3 -std=c++20 -march=native -DWORD_LIMIT=220 ../../../search/select145.cpp -o "$work/select"
cp ../options.txt tree starts "$work/"
cd "$work"
TARGET=52 ./select starts 238 2600 0 <options.txt >proposals 2>progress
cut -d' ' -f1-2 cap238 >trees
grep -nFxf tree trees | cut -d: -f1 >where
test -s where
echo "Rediscovered tree at $(head -n1 where) among $(wc -l <trees) proposals."
