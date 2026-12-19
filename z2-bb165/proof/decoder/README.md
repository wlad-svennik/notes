# A local lower bound for the decoder

Run `python3 -B layout_trace.py selected` from this directory. It prints the number of distinct forks, physical states, eligible sharing pairs, a vertex cover, and the outcome of a finite search for smaller assignments. Add `-v` for the actual sharing.

The table for the 204-symbol word has SHA-256 beginning with `00e7258b`. Its tree uses 86 distinct forks, including the header. Fourteen pairs share a state. A vertex cover of size 14 bounds every such matching by 14. The lower and upper bounds therefore coincide at **72 decoder states in the specified model**. With the inherited 93 states that is 165 working states. This result fixes the tree, the controller and the sharing rule. The lower bound does not extend to other trees, words, controllers or arbitrary Turing machines.

## Model and certificate

The program tree is entered from bit 0 and the auxiliary tree `((Z(C*))+)` from bit 1. Left and right children receive bits 1 and 0 respectively. Collapse identical nonleaf subtrees into forks. Each fork uses one state, possibly shared with one other fork. A pair must consist of a fork x entered only from 1 and a fork y entered only from 0.

For either bit b, write f[b] for the child of fork f selected by b. The additional convention C[1] = Z is permitted. Sharing x and y requires one of the following for each bit.

* The children x[b] and y[b] coincide.
* An existing relay fork r with left child a and right child c has a[b] = x[b] and c[b] = y[b], with a distinct from x and c distinct from y.

These conditions form a bipartite graph of eligible pairs. Every permitted assignment is a matching. Its edges must meet the printed vertex cover, hence its size is at most the size of the cover.

The cover already proves the lower bound for this tree. The checker also traces each actual branch and verifies the assignment passes a stronger acyclicity condition used in the search. A shared branch whose children differ becomes available when it has a relay whose own two branches are available and whose children both have the requested branch available. Initially all unpaired branches, terminals and coincident branches are available. This fixed point is an additional search filter, unnecessary for the lower bound.

## Search and attribution

The saved layout suffices for deterministic reconstruction. The search code adapts the R. Gutin NF_Fused98_Search compiler. It uses annealing, shared-phrase substitutions and bipartite matching, then resolves dependencies in the physical decoder. The first field of `selected.layout` specifies the chosen rows as zero-based row.option pairs referring to `options.txt`. The second field is the binary tree. It is followed by the decoder size, entry, header, reset and auxiliary state indices, then the signed transitions. The last program row is fixed. The archived options are inputs to exploration. The Lean certificate applies to the selected word and the exact saved table only.

For an optional new search with a GNU C++20 compiler, run `g++ -std=c++20 -O3 -march=native -DWORD_LIMIT=320 search.cpp -o search` followed by `./search 60 9234241 3 selected.layout < options.txt > trial.tbl`. The third argument selects the multiple-choice row format. The search is time-limited and stochastic. Its output need not equal the selected layout. Running `python3 -B replay.py` leaves the stored results untouched.

## How to read the table

A line gives the current state, read bit, write bit, direction L or R and next state. Start in state 0 scanning an arbitrary origin on an all-zero, two-way infinite tape. The number of working states is half the number of lines. The next unused label means halt. Its only incoming transition is from state 44 on bit 0. The state count excludes this label.

The template is the NF130 reference in R. Gutin's NF_Fused98_Search package. Its SHA-256 appears in the package manifest. Of its 130 working states, 37 implement the decoder. The other 93 are retained, with entry routes adjusted and the three pairing-loop edits from the same package applied to states 66 and 67. Repeat subtrees can share a decoder state. A second saving uses one state for two subtrees entered from opposite bits. If their desired children differ, the state takes a detour to an existing fork to inspect the caller. The search allows detours that use other shared states and checks the resulting bit paths.

## What the finite checks cover

1. Render the twelve rules using `rules.py` and compare them with the selected postfix rows. Rebuild the decoder and the binary transition table. Compare every byte to the stored table and check graph reachability, the sole halt transition and word order.
2. Start from the blank tape and simulate until state 127, head position −10 and the exact translated startup tape coincide. The checkpoint has address 598, registers 0, 0, 9, 0, 30, 0, 49 and pad length 443.
3. Independently generate the register instruction graph. Compute a fixed point of the registers that could be nonzero at each instruction. Starting from the checkpoint, simulate controller actions in the 50-cell control window for all enabled return branches. Check that every instruction has a unique control code at its gate, that the only extra operations are decrements on definitely empty slots, and that the halt path corresponds to the register halt. The register program counters are labels in this checker only. They do not add Turing states.
4. Check the register engine transitions, thirteen short local traces, 768 ordinary register cases, 600 installation cases and one invalid borrow example. The last tests are finite examples. The Lean proof provides the separate argument for all register values.


The controller checker adapts NF_Fused98_Search/search, which credits wlad-svennik/notes, nf-axcount-bb138/proof/standalone.py. The main Lean project verifies the arithmetic interpretation separately.

## A separate search for 164 states

The [merge scan](merge_scan.cpp) tests a restricted family of edits to the **physical** 165-state machine. To reproduce it from this directory using GNU C++20, run

```sh
g++ -std=c++20 -O3 -march=native merge_scan.cpp -o merge_scan
python3 -B windows.py > windows.txt
cat ../source/machine.tm windows.txt | ./merge_scan
```

The scan considers label 1 and labels 27 through 164 except 32, 47 and 127. This gives 136 labels and 9,180 unordered pairs. For each pair all incoming edges to either label reach a single new state. Each of its two actions may write either bit, move either way and enter any surviving working state, including itself. When one of the two labels is 44, the old halting action is also allowed. Other transitions are left in place.

The test requires the same exit state, head position and complete 50-bit control window for each of 4,048 original scans. Each changed suffix must do so within 480 steps of the first affected visit. To prune the search, try each action separately and defer a test if it reaches the still unknown action. Then test all surviving pairs of actions with both specified. The [result](../merge.log) excludes a saving only within these restrictions. Changed intermediate windows, changes to the register engine, simultaneous edits to other transitions, longer paths, and other program trees remain open. This optional finite calculation is separate from the Lean theorem.

## Deleting a state and changing each incoming action

The [deletion scan](delete_scan.cpp) removes one label outright. It can replace each incoming action independently. For example, if two different instructions led to a removed state, the replacement actions may now lead to two different destinations. The scan uses the same windows, exits and 480-step limit as the merge scan. The budget starts at the first edited instruction in each window.

Use the `windows.txt` generated above. From this directory run

```sh
g++ -std=c++20 -O3 -march=native delete_scan.cpp -o delete_scan
cat ../source/machine.tm windows.txt | ./delete_scan
cat ../source/machine.tm windows.txt | ./delete_scan --extra > extra-run.log
cat ../source/machine.tm windows.txt | ./delete_scan --refine extra-run.log
```

* **Incoming actions alone.** The labels are those of the merge scan except 44, which carries the halt edge. Each affected instruction can write either bit, move either way and enter any of the 164 surviving working states. The [run](../delete.log) excluded all 135 deletions in this family.
* **One additional editable action.** The `--extra` option allows an edit to any one other nonhalting action at a surviving label in the original 136-label list. This gives 36,085 choices of removed label and additional action. With an 80,000-trial budget per choice, the [run](../extra.log) excluded 34,677 choices and left 1,408 unresolved. It found no reduction. Each `Unresolved x i` line gives the deleted label and the additional action index $i=2q+b$.
* **Retry the unresolved cases.** The `--refine` option reads that list and first eliminates actions that already fail on windows reaching the edited instruction first. It branches on the shortest remaining list of actions, breaking ties by the number of waiting windows, with a budget of 90,000 trials per case after this filter. This [second pass](../refine.log) excluded another 407 cases. In total **35,084 choices were excluded and 1,001 remain unresolved**. The reported trial count for this pass excludes the initial filter.

The search stops each simulated window at its first unassigned action and retains the remaining step budget. By default it branches on the action with the most waiting windows. Once assigned, an action is used consistently on every visit. A wrong final configuration or an expired budget rejects that branch. Only a complete search with no trial cutoff excludes a case. These experiments leave changes to the controller representation and the choice of program tree open.
