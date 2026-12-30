#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
export PYTHONDONTWRITEBYTECODE=1
case "${1:-all}" in
  all|core|nf|search|python) mode=${1:-all} ;;
  *) echo 'Usage: bash verify.sh [all|core|nf|search|python]' >&2; exit 2 ;;
esac
tmpdir=$(mktemp -d)
trap 'rm -rf "$tmpdir"' EXIT
sha256sum --check --quiet SHA256SUMS
python3 -B verify.py
if [[ $mode == python ]]; then exit 0; fi
if [[ $mode == search ]]; then
  cd Scanner
  for x in infinite rapid; do
    "${CXX:-c++}" -std=c++17 -pthread -O3 "$x.cpp" -o "$tmpdir/$x"
  done
  "$tmpdir/infinite" <witness.txt | tee "$tmpdir/infinite.log"
  diff -u infinite.log "$tmpdir/infinite.log"
  "$tmpdir/rapid" 1 1 160 "${SEARCH_THREADS:-4}" <witness.txt | tee "$tmpdir/rapid.log"
  diff -u rapid.log "$tmpdir/rapid.log"
  exit 0
fi
lean --version
if [[ $mode == nf ]]; then
  lake build +TenMachines.NF +TenMachines.Scanner
  exit 0
fi
lake build +TenMachines.All +TenMachines.Saving +TenMachines.Scanner +OpenTuring.Machine.Packed.Table
if [[ $mode == core ]]; then exit 0; fi
lake build +TenMachines
lake env lean Audit.lean >"$tmpdir/axioms.log"
python3 -B audit.py "$tmpdir/axioms.log"
# Recheck selected proof modules with Lean's separate replay command.
# Use separate calls for the large aggregate modules.
(
  ulimit -s 131072 2>/dev/null || true
  export LEAN_NUM_THREADS=1
  export LEAN_PATH="$PWD/.lake/build/lib/lean"
  for x in Shortcut Timing Files Bridge BinaryTM Saving Scanner All NF Other; do
    leanchecker -v "TenMachines.$x"
  done
  lean Single.lean
  echo "Replayed OpenTuring.Machine.Packed in isolation."
  for x in Machine.Packed.Format Machine.Packed.Table Machine.PartialRun Machine.Simulation Verification.PackedReplay; do
    leanchecker -v "OpenTuring.$x"
  done
)
