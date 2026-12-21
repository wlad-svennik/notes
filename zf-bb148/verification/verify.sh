#!/bin/sh
set -eu
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
python3 compare.py
python3 replay.py
python3 crosscheck.py machine.tm word.txt ZF_Fusion_157.tm
python3 command_tests.py
python3 negative.py machine.tm word.txt ZF_Fusion_157.tm
python3 split_bound.py
