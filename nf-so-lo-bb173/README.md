# A 173-state candidate for NF + SO + LO

R. Gutin · 20 December 2026

[Binary table](NF_SO_LO_173.tm) · [Research note](proof/NF_SO_LO_173.pdf) · [Lean archive](NF_SO_LO_173_Lean.zip) · [Proof and replay instructions](proof/)

The [machine](NF_SO_LO_173.tm) runs forever on the blank tape exactly when a
specified algebra of points and unary maps has a model. The proposed comparison
with NF + Small Ordinals + Large Ordinals relies on two further written arguments.

## What Lean proves

[MeasuredMachine.machine_iff_model](proof/source/Conclusion.lean) combines two results.

1. [Z160.machine_to_rules](proof/source/Verify.lean) verifies the literal table and proves that the machine halts exactly when its rules generate the number 2.
2. [PointModel.model_iff](proof/source/Equivalence.lean) proves that the rules fail to generate 2 exactly when [Upper.Realization](proof/source/Upper.lean) has an inhabitant.

The machine starts in state 0 at the origin of an all-zero, two-way infinite tape.
There are 346 transitions for working states 0 through 172. The sole halt transition is
`44 0 0 L 173`.

## How the decoder saves two states

The first eleven rows and the 93 interpreter states are unchanged from the
[175-state machine](../nf-so-lo-bb175/). In [row B](proof/Rows.md) the two
arguments supplied to the payload function have exchanged places.

| Table | Last row | Distinct internal subtrees | Fork states | Comparison state |
|---|---|---:|---:|---:|
| 175 | $D(a,c,ba)\sim D(c,a,bc)$ | 99 | 81 | 1 |
| 173 | $D(a,c,bc)\sim D(c,a,ba)$ | 100 | 79 | 1 |

Both programs have 292 postfix symbols. In the [new decoder](proof/decoder/),
21 states serve more than one subtree by inspecting earlier bits on the tape.
This gives $93+79+1=173$ working states.

Applying the new row to constant maps gives symmetry in the first two
arguments of $D$. This recovers the old comparison law in the quotient.
The proofs are in [Points.lean](proof/source/Points.lean) under
`reverseCollapse` and `collapse`.

## Comparison with NF + SO + LO

The [model construction](proof/Argument.md) compares the algebra with $T_U$,
a set theory with an inaccessible largest cardinal and a normal uniform
ultrafilter on its available subsets. The second step uses Theorem 21.1 and
§21.6 of R. Gutin and E. Glazer, *Choice and Consistency Strength in NF and NFU*,
version 15. The manuscript gives a written equiconsistency claim covering the
removal of CS from NF + CS + SO + LO.

Both steps remain outside the Lean theorem. The release makes no claim of a
formalized refutation translation or an independence bound under NF + SO + LO’s
own consistency assumption.

## Reproduce the checks

Run the following from this directory with Python 3 and Lean 4.35.0.

```sh
cd proof
sha256sum -c SHA256SUMS
(cd decoder && python3 -B replay.py)
NJ=2 python3 -B build.py
python3 -B negative.py
REPLAY=0 python3 -B audit.py
```

The [build log](proof/verification.log) covers 147 Lean modules. See the
[dependency audit](proof/audit.log) and [kernel replay of 12 selected modules](proof/checked.log). The [mutation tests](proof/negative.log) check that Lean
rejects a changed transition and a changed program symbol. The [finite replay](proof/replay.log)
checks 431,502 startup steps and 5,296 controller phases.

The [original archive](NF_SO_LO_173_Lean.zip) contains the proof sources,
the table, the note and the [reproducible search](proof/search/repeat.sh).
