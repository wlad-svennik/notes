#!/bin/sh
set -eu
cd "$(dirname "$0")"
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT
python3 -B -c 'from polish9 import choices; from gen import write; import sys; write(choices(1),sys.argv[1])' "$scratch/options"
cmp "$scratch/options" ../decoder/options.txt
g++ -O3 -std=c++20 -march=native -DWORD_LIMIT=400 strict.cpp -o "$scratch/anneal"
"$scratch/anneal" start.init 74723 301 0 < "$scratch/options" > "$scratch/hits"
grep -Fqx -f ../decoder/selected.layout "$scratch/hits"
echo 'Reproduced the saved layout.'
