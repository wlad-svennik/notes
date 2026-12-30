#!/usr/bin/env bash
set -euo pipefail
if (( $# > 1 )); then echo 'Usage: bash check.sh [path/to/NF_CS_Full_Lean]' >&2; exit 2; fi
if (( $# )); then base=$(cd "$1" && pwd); fi
cd "$(dirname "$0")"
export LEAN_PATH="$PWD/out"
mkdir -p out/OpenTuring/Machine/Packed out/OpenTuring/Verification
build_lean_module() {
  echo "Checking $1"
  lean -j1 -DElab.async=false -o "out/$1.olean" "$PWD/$1.lean"
}
lean --version
for m in OpenTuring/Machine/{PartialRun,Packed/Format,Packed} OpenTuring/Verification/PackedReplay Literal134 Exact134 Replay134; do
  build_lean_module "$m"
done
leanchecker Exact134
leanchecker Replay134
if (( $# )); then
  cmp Ax134.tm "$base/lean/machine.tm"
  test -f "$base/build/EndToEnd.olean" || { echo 'Build EndToEnd first.' >&2; exit 1; }
  if [[ -z ${AX_MATH_PATH:-} ]]; then
    AX_MATH_PATH=$(cd "$base/deps/nf-interp/standalone" && unset LEAN_PATH && lake env python3 -c 'import os;print(os.pathsep.join(os.path.abspath(p) for p in os.environ["LEAN_PATH"].split(os.pathsep)))')
  fi
  export LEAN_PATH="$PWD/out:$base/build:$AX_MATH_PATH"
  build_lean_module Adapter
  build_lean_module Verified134
  leanchecker Adapter
  leanchecker Verified134
fi
echo 'Checks passed.'
