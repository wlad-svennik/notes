#!/bin/sh
set -eu
cd "$(dirname "$0")"
export LEAN_PATH="${ZOUT:-$PWD/../build}"
for name in Positive Realize158 Language Ground Compact158 Sound158 Complete158 Define158 Pair158 Points158 Read158 Quant158 Transfer; do
  echo "Compiling $name"
  lean -j1 -DElab.async=false -o "$LEAN_PATH/$name.olean" "$name.lean"
done
leanchecker --verbose Positive Realize158 Language Ground Compact158 Sound158 Complete158 Define158 Pair158 Points158 Read158 Quant158 Transfer
