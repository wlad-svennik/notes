#!/bin/sh
set -eu
cd "$(dirname "$0")"
d=../${1:-build-machine}/NF_CS_Full_Lean/build
if ! test -f "$d/Compile133.olean"; then
  echo "Run the bundle's Numerical or EndToEnd build first and supply its folder name." >&2
  exit 1
fi
export LEAN_PATH="$(cd "$d" && pwd)"
lean -j1 -DElab.async=false -o "$LEAN_PATH/SingleField.olean" SingleField.lean
leanchecker SingleField
