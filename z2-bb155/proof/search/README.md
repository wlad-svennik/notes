# Reproduce the final search

From the proof directory, with GNU C++20 and Python 3, run

```sh
sh search/run.sh
```

[The script](run.sh) compiles the search in a temporary directory. It feeds the search a [predecessor tree](seed.tree) and [row options](../decoder/options.txt). The predecessor differs from the final word in row H and contains no wiring. Each option tag names a zero-based row and a zero-based variant within that row. These are search candidates. Only the selected program has the [machine proof](../source/Verify155.lean).

The search first repairs the old bracketing for the changed word. It then varies the row order, option indices and parse, preserving repeated contiguous subtrees where possible. The last row remains P. It scores a tree by distinct forks, estimates how many incoming slots may share a state, and constructs explicit transitions for promising trees. The scanner filters out unsuitable paths. A low score alone does not show that the controller works.

The reproduction uses random seed 536380, with a limit of 25 rounds. The first complete 62-state layout must match [selected.layout](../decoder/selected.layout) byte for byte. Only then does the script run [the independent table and controller checks](../decoder/replay.py). The [recorded run](reproduction.log) used GCC 14.2.0 on x86-64 Linux. Floating-point or compiler differences may change the search trajectory. The saved layout permits direct replay without running the search.

## Layout format

The first two fields are the ordered option tags and a fully parenthesized binary tree. Flattening the tree gives the concatenated postfix word. The next five integers specify cost, program entry, header entry, reset and comparison. The remaining integers are pairs of transitions, one for each bit, beginning at decoder index 6. Indices 0 through 5 are the terminals `ABCZ*+`. A negative destination reverses the usual direction of travel. [assemble.py](../decoder/assemble.py) maps these indices to physical state numbers and handles the special terminal exits.
