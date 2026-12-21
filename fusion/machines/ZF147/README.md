# Zermelo–Fraenkel set theory in 147 states

R. Gutin · [Fusion architecture](../../) · [Earlier ZF 148 machine](https://github.com/wlad-svennik/notes/tree/main/zf-bb148)

[Binary table](machine.tm) · [Eight rows](word.txt) · [Equations](formulas.py) · [Wiring](selected.layout)

On a blank two-way tape, start in state 0. There are 294 transitions and
one halt edge, `44 0 0 L 147`. The 152-symbol program uses 53 decoder
states including reset, one comparison state and 93 fixed states.

The combined Collection and Power Set equation keeps separate bounds
for a class and for its subset codes. Reversing the pair that carries
the input and code, and exchanging the last two rules, preserves the
152-symbol length while saving a decoder state. [The transfer check](compare.py)
compares the earlier ZF program and Z₂ decoder seed.

Sections ZF 1–6 of the [paper](../../paper/Fusion_Three_Theories.pdf)
prove the two directions, including the exceptional case for raw zero.
Section ZF 3 recovers Regularity without a separate row. Section ZF 7
shows why identifying the two bounds leads to a diagonal contradiction.

The decoder uses 32 left slots, 36 right slots and 15 shared states.
The [matching certificate](../../engine/matching.py) proves optimality
only for the selected trees under the restricted sharing rule.

## Verification

From this directory run `sh verify.sh` to reproduce [the finite checks](checks.log).
The separate command `sh search/reproduce.sh` reconstructs the wiring using
GNU C++20. For a clean Lean build run

```sh
cd ../../proof
python3 -B build.py ZF147
```

[Lean replay](../../proof/logs/ZF147.log) · [Literal table theorem](../../proof/instances/ZF147/Verify.lean) · [Point quotient](Points.lean) · [Proof scope](../../proof/)
