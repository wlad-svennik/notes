# ZF Fusion 148

R. Gutin · 21 December 2026

The blank-tape machine in `machine.tm` has 148 working states and 296 transitions. The mathematical argument in **ZF_Fusion_148.pdf** identifies its halting with inconsistency of ZF. The file `ZF_Fusion_148.tex` is the source. Each machine line lists state, bit read, bit written, move and destination. Start in state 0. The sole halt edge is `44 0 0 L 148`.

Machine SHA-256

    cee2904dcce15fe1997d710e91c17faa7ceef8162e2d0c77e29e2b644c5c67d6

## What changed

Row 5 of the new program is the PA and Z₂ preimage rule with a dummy second component. A prefix is injective by the diagonal law. Applying the rule to a prefix and cancelling gives an identity. Applying the rule to that identity gives the first projection. Duplicating an input in a pair gives ordinary preimages. In the converse model, the action of H(c) chooses a preimage of the first projection of its input. The separate storage table at Q(H(c)) still bounds the codes for all definable subsets of the chosen small class. This is the point where ZF needs more than the arithmetic programs.

| New row | Purpose | ZF 150 row | PA 144 and Z₂ 145 row |
|---|---|---|---|
| 1 | Collection and Power Set | 1 reversed | replaces 6 |
| 2 | Compatibility of D | 8 reversed | 4 |
| 3 | Pointwise pairing | 3 | 1 |
| 4 | Composition | 4 reversed | 2 |
| 5 | Preimage and projection | replaces 6 and 7 | 3 |
| 6 | Diagonal | 5 | 5 |
| 7 | Common right endpoint | 2 | 7 |
| 8 | Prefix | 9 | 8 with conclusion reversed |

The numerical program loses six symbols, from 158 to 152. The chosen layout needs 54 decoder states including reset, one comparison state and 93 fixed states. Row 8 alone requires positive a. Every row requires positive c. Section 02 of the paper addresses orientation and zero.

## Recheck the result

Use a Unix shell and standard Python 3 with assertions enabled. Run these from the extracted directory.

```sh
sha256sum -c SHA256SUMS
sh verify.sh
```

- `compare.py` checks the syntax correspondence against the three saved programs in `origins`. The proof of the new rule is in the paper.
- `formulas.py` spells the exact equations. `replay.py` rebuilds the physical table from `selected.layout`, the row choices and the 130-state template, checks equality of all bytes, then checks startup, the engine and the controller.
- `crosscheck.py` uses a separate implementation. It compares 66 engine transitions to `ZF_Fusion_157.tm`, simulates startup and checks routes over the reachable instruction and support pairs. `command_tests.py` runs bounded tests. `negative.py` injects seven faults that must be rejected.
- `split_bound.py` traces the shared decoder and checks a relaxed matching bound. `checks.log` records a successful run.
- `Unary.md` and `Bridge.md` give the register and enumeration arguments. The PDF includes these arguments and both directions of the mathematical interpretation. The new table has no end-to-end Lean certification in this archive. No formalization over a specified weak base or global optimality claim is made.

## Optional searches

The two searches need a C++20 compiler with GNU headers and can be skipped when checking the result.

```sh
sh search/reproduce.sh
sh further/run.sh
```

The first command starts from arithmetic decoder seeds, tries row orderings, orientations and tree changes, and checks that a run using seed 146 emits the exact selected wiring. The recorded run used 4,500,511 moves. Search trajectories can depend on compiler and platform. Only the selected program is asserted to have the stated interpretation.

The second command tests additional reductions with the selected program. The first search tries redirecting incoming transitions to eliminate each of 112 selected states, keeping the other transitions fixed. The second considers 6,105 pairs and changes the merged state's transitions. Both require the recorded controller behavior within bounded paths. The pair test also uses a restricted shortcut for the selector chains. Neither produced a surviving candidate. This leaves 147 open. The source, settings and run logs are in `further`.
