# Packing the selected decoder into 61 states

[Packing154.optimum](Packing.lean) proves a sharp bound for one finite problem. We fix the [ordered parse](../decoder/selected.layout), its header, the restriction of one interpretation per incoming bit and the inductive relay rule below. The theorem `exact_tree` checks the rendered trees against the layout and [the 176-symbol word](../source/word.txt).

A slot is a distinct internal subtree together with the bit for entering it. Including the header, there are 74 distinct internal subtrees, 40 slots entered on 1 and 40 on 0. A state interpreting one slot of each kind saves a state. Each slot can occur in at most one such pair.

To share subtrees $(x,y)$, check each outgoing branch $f$ separately. Equal children $f(x)=f(y)$ suffice. Otherwise a relay must offer a pair $(a,b)$ satisfying

$$
a\ne x,\quad b\ne y,\quad f(a)=f(x),\quad f(b)=f(y).
$$

The relay can use both children of any existing fork. For any previously justified share $(u,v)$ it may also combine the left child of $u$ with the right child of $v$, or vice versa. Terminal C has a virtual left edge to Z. The inductive relation `Share` permits any finite depth of relays. This test relaxes the wiring problem by ignoring some caller histories and allowing auxiliary shares that need not coexist.

There are 25 direct pairs. The recursive rule adds none. A set of 19 slots on the 1 side covers every allowed pair. Each matching uses each of those slots at most once, so it saves at most 19 states. The witness `packing` gives 19 disjoint shares. The exact cost is $40+40-19=61$.

The [Python trace](trace.log) separately follows the selected wiring to recover these pairs and check the reset. Comparison and reset both fit within the 61 states. The [machine proof](../source/Verify154.lean) verifies the actual tape behaviour independently. Different bracketings, programs or sharing rules lie outside this bound.

From the proof directory, run

```sh
python3 -B decoder/split_bound.py
python3 -B packing/check.py
```

The second command checks the generated finite data, compiles `Packing.lean` and [replays it](verification.log) with Lean 4.35.0.
