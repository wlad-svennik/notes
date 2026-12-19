# The 67-state bound for these trees

The [Lean file](Packing.lean) proves a finite minimum for a particular way of storing the program and header. It uses the same [layout](../decoder/selected.layout) and [word](../source/word.txt) as the machine. This proof is separate from the halting equivalence.

Run `python3 -B packing/check.py` at the project root. The script reconstructs the finite data from the layout, elaborates the Lean file in a temporary directory and runs the kernel replay. See [verification.log](verification.log).

## What is fixed

* Each ordered subtree is identified by its two children. Leaf labels 0 through 5 denote the symbols `A B C Z * +`. The value 87 means a missing child. For relays only, the extra child of `C` on 1 is `Z`.
* A slot consists of a fork and the bit on entry. The same fork reached on different bits can use different states. Occurrences with the same fork and the same incoming bit use a single slot.
* A state can serve at most one slot of each bit. Opposite slots may share if, on each branch, the desired children coincide or an existing fork can act as the relay specified in [the decoder notes](../decoder/README.md). This defines a bipartite matching problem.
* A separate comparison costs one state unless the specified pattern occurs. No additional reset charge is imposed. The layout already handles the reset.

## Certificate

`exact_tree` renders both roots, checks the program tree inside the exact layout file and matches its leaves to all ten lines of the program. `shape` checks that the finite graph is ordered, has distinct child pairs and has no unreferenced forks. `entries` checks 38 slots entered from a 1 and 48 from a 0. The five forks with both incoming bits each contribute two slots.

Of these 86 slots, at most 20 pairs can share. The theorem `covering` checks that every compatible pair uses a member of a specified 20-element list on the 1 side. In a matching those members cannot repeat, as proved in `limit`. Conversely, `witness` exhibits 20 disjoint compatible pairs. The theorem `needs_comparison` checks that no existing fork has the pattern to replace the comparison. Thus `optimum` gives $86-20+1=67$.

The matching problem allows a pairing based on local compatibility alone. The [separate trace](../decoder/split_bound.py) follows the selected assignment through the actual relays and checks its 20 pairs, including the five folds of a fork into itself. Its [log](../packing.log) reports 33 eligible edges. The main Lean proof checks the behavior of the complete machine directly.

Changing the tree, using other kinds of relay, splitting an entry according to more history, or changing the comparison method is outside this result. The theorem does not establish a lower bound for arbitrary Turing machines.
