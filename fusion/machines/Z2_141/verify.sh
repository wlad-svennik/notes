#!/bin/sh
set -eu
cd "$(dirname "$0")/../.."
exec sh verify.sh Z2_141
