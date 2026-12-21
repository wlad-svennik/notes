#!/bin/sh
set -eu
cd "$(dirname "$0")"
base=$(pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cp ../word.txt ../machine.tm ../check.py paths.py merge_routes.py "$work"
g++ -std=c++20 -O3 direct.cpp -o "$work/direct"
g++ -std=c++20 -O3 pairs.cpp -o "$work/pairs"
cd "$work"
python3 -B paths.py >tests
./direct <tests >survivors 2>direct.log
python3 -B merge_routes.py
./pairs >hits 2>pairs2.log
test ! -s survivors
test ! -s hits
cmp direct.log "$base/direct.log"
cmp pairs2.log "$base/pairs2.log"
echo "Reproduced the two bounded searches."
