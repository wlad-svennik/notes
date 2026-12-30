# Replaying the 134-state NF + AxCount search

Run these commands in the directory containing `replay.py`. The Python checks use only the standard library. Keep assertions enabled. The two C++ options use GNU g++ with C++20 support on Linux and create their working files in a temporary directory.

## Check the saved result

```sh
python3 replay.py
```

This rebuilds the 135-state predecessor, regenerates the variant dictionary, assembles the recorded 134-state layout and checks the transition and word hashes. To save the results, use a fresh output directory.

```sh
python3 replay.py --output rebuilt
```

The four output files are `reference135.tm`, `machine.tm`, `word.txt` and `decoder.layout`. Pass `--reference DIR` to compare the result byte for byte with the released `machine.tm` and `word.txt` in DIR. The script also compares `reference135.tm` when present.

## Rebuild the decoder

```sh
python3 replay.py --route
```

This fast check passes the selected rows and the winning binary parse tree to the C++ decoder. It reconstructs every numeric field of the layout and checks all the controller phases again.

## Repeat the search

```sh
python3 replay.py --search
```

This compiles the original search driver and repeats the first 26.2 million evaluations from the initial layout. It takes several minutes on one CPU core. A successful run finds the saved layout and passes the same finite checks. The stochastic trajectory can vary across compiler versions, processors and floating-point settings. The saved result and the fast decoder check are available independently.

The expected SHA-256 digest of `machine.tm` is `aecc2dc9e7d4bddfad9a2c591910fe7a171128ba46ebb2f8e86ed2e49ae3d840`.

[Search notes](SearchNotes.md) explain the reduction and the limits of the checks. [Sources and credits](SOURCES.md) identify the underlying work. The separate Lean theorem `CountingMachine.file134` establishes the result for the exact table.
