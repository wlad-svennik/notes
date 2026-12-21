# Second-order arithmetic in 141 states

R. Gutin · [Fusion architecture](../../) · [Earlier Z₂ 145 machine](https://github.com/wlad-svennik/notes/tree/main/z2-bb145)

[Binary table](machine.tm) · [Eight rows](word.txt) · [Equations](formulas.py) · [Wiring](selected.layout)

On a blank two-way tape, start in state 0. There are 282 transitions and
one halt edge, `44 0 0 L 141`. The 139-symbol program uses 47 decoder
states including reset, one comparison state and 93 fixed states.

A repeated nine-symbol expression in the first row lets the decoder
reuse the code for a table read. The [mathematical proof](Transfer.md)
uses two readings to obtain a nonempty invariant class and then recovers
a prescribed starting point. The theory has full comprehension in the
two-sorted proof system.

The decoder uses 28 left slots, 31 right slots and 12 shared states.
Eleven branches look back two bits. The optional
`sh search/first/reproduce.sh` recovers the preceding layout.

The interpreter looks for a [POPWIP](../../proof/POPWIP.lean) proof of
the sequent $\vdash 0\sim 1$. The [joint paper](../../paper/Fusion_Three_Theories.pdf)
gives the eight axiom schemata and the interpretation.

## Verification

From this directory run `sh verify.sh` to reproduce [the finite checks](checks.log).
The separate command `sh search/reproduce.sh` reconstructs the wiring using
GNU C++20. For a clean Lean build run

```sh
cd ../../proof
python3 -B build.py Z2_141
```

[Lean replay](../../proof/logs/Z2_141.log) · [Literal table theorem](../../proof/instances/Z2_141/Verify.lean) · [Point quotient](Points.lean) · [Proof scope](../../proof/)

[Both directions in Lean](../../proof/model/Z2_141/Converse.lean) · [Model replay](../../proof/logs/Z2_141-model.log)
