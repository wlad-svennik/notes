#!/bin/sh
set -eu
dest=$1
cd "$(dirname "$0")/../../openturing-machines"
mkdir -p "$dest"
export LEAN_PATH="$dest" LEAN_NUM_THREADS=1
set -- OpenTuring/Machine/PartialRun OpenTuring/Machine/Packed/Format \
  OpenTuring/Machine/Packed OpenTuring/Machine/Simulation \
  OpenTuring/Verification/PackedReplay TenMachines/BinaryTM \
  TenMachines/Shortcut TenMachines/Files TenMachines/Bridge
for name do
  echo "Building $name"
  mkdir -p "$dest/$(dirname "$name")"
  lean -j1 -DElab.async=false -o "$dest/$name.olean" "$PWD/$name.lean"
done
