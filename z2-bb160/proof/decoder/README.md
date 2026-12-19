# The 67-state decoder

Ten rules give 179 postfix symbols. Their program tree and the short header use 66 physical states. State 159 carries out a separate comparison. Together with 93 retained states from the NF130 register machine, this gives **160 working states**.

## Reproduce the machine

Run `python3 -B replay.py` from this directory with Python 3.9 or later and assertions enabled. It takes no search step and leaves the saved files untouched. The [rule renderer](rules.py) builds the ten rows in order. The [assembler](assemble.py) and [replay script](replay.py) combine the [saved layout](selected.layout), [row options](options.txt) and [template](template130.tm). They check the [word](../source/word.txt) and [table](../source/machine.tm) byte for byte.

Each table row gives current state, read bit, write bit, direction and next state. Start in state 0 on an all-zero two-way infinite tape. State 160 means halt. The only transition into it is `44 0 0 L 160`.

The [finite tests](check.py) check graph accessibility and run 431,118 steps from the blank tape. The checkpoint has state 127, head position −10, control address 598, registers 0, 0, 9, 0, 30, 0, 49 and padding length 443. The controller check follows every enabled return branch for 2,372 nonterminal instructions, covering 3,481 controller phases and 3,520 gate visits. It admits extra decrements only on slots known to be empty. The script also checks thirteen local traces, 768 ordinary register cases, 600 installation cases and an invalid borrow example. These finite checks are separate from the Lean proof of the simulation for unbounded register values.

## How two forks share one state

The program tree is entered from a 0, the header `((Z(C*))+)` from a 1. Left and right branches receive bits 1 and 0 respectively. State 109 implements both `(C(*+))` and `(C*)`. The former is always entered from a 1 and the latter from a 0.

* On a 1 both need `C`, so state 109 goes left to state 61.
* On a 0 state 109 moves right to 103 to inspect the caller. A previous 1 sends the head back left to 79. The original 0 then sends it left to 78 for `(*+)`. A previous 0 sends the head back left to 108. The original 0 then sends it left to 62 for `*`.

Each route preserves the tape. The detour uses states already present in the decoder.

The reset operation also reuses a fork. State 61 on a 1 moves right to 71, the fork `((Z+)*)`. A 0 takes it left to 62 for `*`. Two successive 1s pass through 70 and reach 60 for `Z`. The comparison uses its own state. State 40 on a 0 goes left to 159, which dispatches to 120 on a 0 and 69 on a 1.

## Restricted optimality

Run `python3 -B layout_trace.py selected -v` to see every shared fork. Its decoder indices are local to the layout. For instance, local indices 7 and 41 are physical states 71 and 109.

The program tree and header contain 181 nonleaf occurrences. Collapsing equal subtrees gives 81 distinct forks. The model assigns one state to each fork, allowing two to share if one is entered only from a 1 and the other only from a 0. There are 36 forks of the first kind and 40 of the second. Five are entered from both sides.

Write $f[b]$ for the child on bit $b$, with the extra convention `C[1] = Z`. For a fork $x$ entered from 1 and a fork $y$ entered from 0, one of the following must hold for each bit $b$.

* The two desired children $x[b]$ and $y[b]$ coincide.
* An existing relay fork with left child $a$ and right child $c$ has $a[b]=x[b]$ and $c[b]=y[b]$, with $a\ne x$ and $c\ne y$.

The two classes and 23 eligible pairs form a bipartite graph. The [matching checker](bound.py) exhibits a cover of 15 vertices and verifies that it meets every edge. A matching can therefore have at most 15 edges. The saved assignment uses 15 pairs. The [branch tracer](layout_trace.py) checks every actual bit path. The [dependency checker](enumerate_models.py) verifies the additional acyclicity condition used in the search.

This gives $81-15=66$ states for the two trees. The template requires a separate comparison state unless an existing fork has `*` as its left child's left child and `(B*)` as its right child's left child. The checker confirms this pattern is absent. The restricted minimum is therefore **67 decoder states**. This finite Python bound fixes the trees, sharing rule and comparison method. Other trees, programs, controllers and methods remain open.

## Run a new search

The search adapts the NF_Fused98_Search compiler and the NF130 reference table. It uses simulated annealing, repeated phrase substitutions, bipartite matching and dependency checks. With a GNU C++20 compiler, run

```sh
g++ -std=c++20 -O3 -march=native -DWORD_LIMIT=300 search.cpp -o search
./search 60 9234241 3 selected.layout < options.txt > trial.tbl
```

The third argument selects the multiple-choice row format. Each layout line begins with zero-based row.option pairs, then the tree, decoder size, entry, header, reset and comparison indices, followed by signed transitions. A negative comparison index requests the separate state. The last program row is fixed. The search is stochastic and time limited. Only the selected program and table are covered by the supplied Lean proof.

The assembler redirects the template entry paths and the replay script applies the three NF_Fused98_Search pairing-loop edits at states 66 and 67. The controller checker adapts the finite tests credited to wlad-svennik/notes, nf-axcount-bb138/proof/standalone.py.
