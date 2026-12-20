# Reproduce the final search

From the proof directory, with GNU C++20 and Python 3, run

```sh
sh search/run.sh
```

The [script](run.sh) compiles the [search](search.cpp) in a temporary directory. The [362 starting trees](seeds.tree) are bracketings of the same program, without wiring. The [candidate rows](variants.txt) also include changes to the program. Only the first option in each row, in the original order, occurs in the selected result. The ten selected rows match the 155-state program byte for byte.

The [packing code](cpp/h342.h) builds the header as `(Z(C(*+)))` and estimates how many pairs of subtrees can share a state. This estimate alone can include cyclic dependencies. The search also constructs and tests concrete transitions. The new header changes the address of the first C to 342. The [independent replay](../decoder/replay.py) separately checks the startup tape and every enabled controller return at the new addresses.

The recorded run used random seed 71, at most 60 rounds and GCC 14.2.0 on x86-64 Linux. It [reproduced the selected layout](reproduction.log) byte for byte. Compiler and floating-point differences can affect the trajectory. The [saved layout](../decoder/selected.layout) can be checked without running the search.

## Layout format

The first two fields are the ordered option tags and a fully parenthesized binary tree. Flattening the tree gives the concatenated postfix word. The next five integers specify cost, program entry, header entry, reset and comparison. The remaining integers are pairs of transitions, one for each bit, beginning at decoder index 6. Indices 0 through 5 are the terminals `ABCZ*+`. A negative destination reverses the usual direction of travel. [assemble.py](../decoder/assemble.py) maps these indices to physical state numbers and handles the special terminal exits.
