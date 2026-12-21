#!/bin/sh
set -eu
cd "$(dirname "$0")"
python3 -B replay.py
python3 -B crosscheck.py machine.tm word.txt ZF_Fusion_157.tm
python3 -B command_tests.py
python3 -B negative.py machine.tm word.txt ZF_Fusion_157.tm
