#!/bin/sh
set -eu
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
python3 -B graph.py > "$tmp/graph"
python3 -B graph.py --comparison > "$tmp/change"
g++ -O3 -std=c++20 -march=native physical159.cpp -o "$tmp/pair"
g++ -O3 -std=c++20 -march=native extra159.cpp -o "$tmp/scan"
run_check() {
    out=$1
    input=$2
    shift 2
    "$@" < "$tmp/$input" > "$tmp/$out" 2> "$tmp/progress"
    diff -u "$out.log" "$tmp/$out"
    printf '%s ' "$out"
    cat "$tmp/$out"
}
run_check comparison change "$tmp/scan" incoming 1 2000000 158 158
run_check engine graph "$tmp/scan" engine
run_check startpairs graph "$tmp/scan" prefix
run_check incoming graph "$tmp/scan" incoming 1 300000
run_check pairs graph "$tmp/pair"
python3 -B rejected.py > "$tmp/rejected"
diff -u rejected.log "$tmp/rejected"
cat "$tmp/rejected"
