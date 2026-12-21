# Peano arithmetic in 140 states

R. Gutin · [Fusion architecture](../../) · [Earlier PA 144 machine](https://github.com/wlad-svennik/notes/tree/main/pa-bb144)

[Binary table](machine.tm) · [Eight rows](word.txt) · [Equations](formulas.py) · [Wiring](selected.layout)

On a blank two-way tape, start in state 0. There are 280 transitions and
one halt edge, `44 0 0 L 140`. The 133-symbol program uses 46 decoder
states including reset, one comparison state and 93 fixed states.

The reader acts as a prescribed map on the range of another reader.
Its reserved input supplies a new label. This gives the empty set,
separation and adjunction, and supports induction by reachability.
The [mathematical proof](Transfer.md) constructs the converse using
internally finite dictionaries in any model of PA.

The decoder uses 31 left slots, 29 right slots and 14 shared states.
Five branches look back two bits. See the [search notes](search/).

The interpreter looks for a [POPWIP](../../proof/POPWIP.lean) proof of
the sequent $\vdash 0\sim 1$. The [joint paper](../../paper/Fusion_Three_Theories.pdf)
gives the eight axiom schemata and the interpretation.

## Verification

From this directory run `sh verify.sh` to reproduce [the finite checks](checks.log).
The separate command `sh search/reproduce.sh` reconstructs the wiring using
GNU C++20. For a clean Lean build run

```sh
cd ../../proof
python3 -B build.py PA140
```

[Lean replay](../../proof/logs/PA140.log) · [Literal table theorem](../../proof/instances/PA140/Verify.lean) · [Point quotient](Points.lean) · [Proof scope](../../proof/)

[Both directions in Lean](../../proof/model/PA140/Converse.lean) · [Model replay](../../proof/logs/PA140-model.log)
