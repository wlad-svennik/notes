# Search for the 150-state layout

Run `sh reproduce.sh` in this folder with a GNU C++20 compiler. The
short run reconstructs the wiring in `layout.txt` from the supplied
parse in `tree`. The longer `sh reproduce.sh --rediscover` run starts
from the preliminary parses in `seeds` and uses seed 40100 for 440
rounds. Search trajectories can vary across compilers. The original
compiler was GCC 14.2.0 on x86-64. Verification of the table uses the
selected layout and does not depend on the search.

The code adapts [R. Gutin’s Fusion search](https://github.com/wlad-svennik/notes/tree/149f332fb84dfb1ba59ae2cac7aed308d2e6c690/fusion/search).
It groups repeated subtrees, tries rotations and row order changes, and
tests whether opposite input branches can share a state by moving back
to read an earlier bit. Scores in the annealing log are estimates.
The longer run captures low-scoring trees. It locates the chosen
parse in that list and rebuilds its branch wiring with `wire.cpp`.

## Selected program

Storage has key cb, switch D(c,b,cb), input T(T(d,a),b)
and output [T(c(D(c,b,cb)),bv),v]. The order is 1, 3, 4, 2, 5, 6, 7, 8.
No variables are renamed. Only row 8 requires a>0.

Each line of `options` holds possible postfix spellings for one schema.
The first field of `layout.txt` lists zero-based schema and option indices.
The next field is the complete binary parse. Then come the number of
added states, the entry, header, reset and comparison labels, and pairs
of targets for bits 0 and 1. A negative target means a backward relay.
A comparison label of −1 invokes a separate comparison state included
in the total. There are 93 retained interpreter states and 57 added states.
