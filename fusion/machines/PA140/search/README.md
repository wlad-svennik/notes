# Reproducing the decoder

The saved tree has 133 command leaves. Its shape fixes which command to reach on each branch history. The independent route check in `../../../engine/routes.py` follows the actual wiring.

From this directory run `sh reproduce.sh` with a C++20-capable g++. This compiles `../../../search/wire.cpp`, matches and rewires the tree under a budget of 47 states, and compares the result byte for byte with `../selected.layout`. The expected log is `tree.log`. There are 31 left slots and 29 right slots. Fourteen shared states leave 46 physical decoder states, including reset. A further state handles comparison. Together with the 93 fixed states the total is 140.

The optional longer run `sh rediscover.sh` compiles `../../../search/select.cpp` and searches from the saved 141-state starting layout `first.layout`. It uses seed 84208, target 47 and 590 rounds. On the original build, the winning tree occurred among 4,829 proposals. The script checks that it appears. Both scripts build and run in a temporary directory.

The options file is input to a heuristic search. The mathematical argument in `../Transfer.md` concerns the particular eight rows in `../word.txt`. Run `sh ../verify.sh` for the separate checks of the selected numerical program, transition table and controller.
