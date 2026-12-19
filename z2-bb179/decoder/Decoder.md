# A local lower bound for the decoder

Run `python3 -B layout_trace.py best` beside `best.layout` and `best.word`. It prints the number of distinct forks, physical states, eligible sharing pairs, a vertex cover, and the outcome of a finite search for smaller assignments. Add `-v` for the actual sharing.

The table for the 247-symbol word has SHA-256 beginning with `5fe6ab12`. Its tree uses 103 distinct forks, including the header. Seventeen pairs share a state. A vertex cover of size 17 bounds every such matching by 17. The lower and upper bounds therefore coincide at **86 decoder states in the specified model**. With the inherited 93 states that is 179 working states. This result fixes the tree, the controller and the sharing rule. The lower bound does not extend to other trees, words, controllers or arbitrary Turing machines.

## Model and certificate

The program tree is entered from bit 0 and the auxiliary tree `((Z(C*))+)` from bit 1. Left and right children receive bits 1 and 0 respectively. Collapse identical nonleaf subtrees into forks. Each fork uses one state, possibly shared with one other fork. A pair must consist of a fork x entered only from 1 and a fork y entered only from 0.

For either bit b, write f[b] for the child of fork f selected by b. The additional convention C[1] = Z is permitted. Sharing x and y requires one of the following for each bit.

* The children x[b] and y[b] coincide.
* An existing relay fork r with left child a and right child c has a[b] = x[b] and c[b] = y[b], with a distinct from x and c distinct from y.

These conditions form a bipartite graph of eligible pairs. Every permitted assignment is a matching. Its edges must meet the printed vertex cover, hence its size is at most the size of the cover.

The cover already proves the lower bound for this tree. The checker also traces each actual branch and verifies the assignment passes a stronger acyclicity condition used in the search. A shared branch whose children differ becomes available when it has a relay whose own two branches are available and whose children both have the requested branch available. Initially all unpaired branches, terminals and coincident branches are available. This fixed point is an additional search filter, unnecessary for the lower bound.

The last saving came from replacing the initial decoder assignment in `unpacked.layout`, whose cost was 87. Run `python3 -B repack.py` to enumerate the possible larger matchings on that exact tree, then search their relay choices and verify the first successful reconstruction against `best.tm`. Run `python3 -B replay.py` to independently rebuild from the final layout, check the transition table and print the cover.

## Search and attribution

The saved layout suffices for deterministic reconstruction. The search code adapts the R. Gutin NF_Fused98_Search compiler. It uses annealing, shared-phrase substitutions and bipartite matching, then resolves dependencies in the physical decoder. The first line of `best.layout` records rule family 30. Its row alternatives are listed in `options.txt`, corresponding to `simpler.py` and `resynth.py`. The first field of the second line specifies selected rows in order as zero-based row.option pairs. The last row is fixed.

For an optional new search with a GNU C++20 compiler, run `g++ -std=c++20 -O3 -march=native -DWORD_LIMIT=320 opt.cpp -o opt` followed by `./opt 30 731421 3 seed.layout < options.txt > trial30.tbl`. The third argument selects the multiple-choice row format. The search is time-limited and stochastic. Its output need not equal the selected layout. Running `python3 -B replay.py` leaves the stored results untouched.

## How to read the table

A line gives the current state, read bit, write bit, direction L or R and next state. Start in state 0 scanning an arbitrary origin on an all-zero, two-way infinite tape. The number of working states is half the number of lines. The next unused label means halt. Its only incoming transition is from state 44 on bit 0. The state count excludes this label.

The template is the NF130 reference in R. Gutin's NF_Fused98_Search package. Its SHA-256 is checked before reconstruction. Of its 130 working states, 37 implement the decoder. The other 93 are retained, with entry routes adjusted and the three pairing-loop edits from the same package applied to states 66 and 67. Repeat subtrees can share a decoder state. A second saving uses one state for two subtrees entered from opposite bits. If their desired children differ, the state takes a detour to an existing fork to inspect the caller. The search allows detours that use other shared states and checks the resulting bit paths.

## What the finite checks cover

1. Rebuild the decoder and the binary transition table. Compare every byte to the stored table and check graph reachability, the sole halt transition and word order.
2. Start from the blank tape and simulate until state 127, head position −10 and the exact translated startup tape coincide. The checkpoint has address 598, registers 0, 0, 9, 0, 30, 0, 49 and pad length 443.
3. Independently generate the register instruction graph. Compute a fixed point of the registers that could be nonzero at each instruction. Starting from the checkpoint, simulate controller actions in the 50-cell control window for all enabled return branches. Check that every instruction has a unique control code at its gate, that the only extra operations are decrements on definitely empty slots, and that the halt path corresponds to the register halt. The register program counters are labels in this checker only. They do not add Turing states.
4. Check the register engine transitions, thirteen short local traces, 768 ordinary register cases, 600 installation cases and one invalid borrow example. The last tests are finite examples. Extending the register implementation to all register values requires the inherited unbounded tape argument.


The controller checker adapts NF_Fused98_Search/search, which credits wlad-svennik/notes, nf-axcount-bb138/proof/standalone.py. The finite tests do not establish the arithmetic interpretation, which must be argued separately.
