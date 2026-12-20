# A 175-state candidate for NF + SO + LO

R. Gutin · 20 December 2026

[Binary table](NF_SO_LO_175.tm) · [Research note](proof/NF_SO_LO_175.pdf) · [Lean archive](NF_SO_LO_175_Lean.zip) · [Proof and replay instructions](proof/)

The [machine](NF_SO_LO_175.tm) runs forever on the blank tape exactly when a
specified algebra of points and unary maps has a model. The proposed comparison
with NF + Small Ordinals + Large Ordinals relies on two further written arguments.

## What Lean proves

[MeasuredMachine.machine_iff_model](proof/source/Conclusion.lean) combines two results.

1. [Z160.machine_to_rules](proof/source/Verify.lean) verifies the literal table and proves that the machine halts exactly when its rules generate the number 2.
2. [PointModel.model_iff](proof/source/Equivalence.lean) proves that the rules fail to generate 2 exactly when [Upper.Realization](proof/source/Upper.lean) has an inhabitant.

The machine starts in state 0 at the origin of an all-zero, two-way infinite tape.
There are 350 transitions for working states 0 through 174. The sole halt transition is
`44 0 0 L 175`.

## How the machine saves 67 states

The [twelve rules](proof/Rows.md) fit into 292 postfix symbols. The witness map
selects an input at which a represented function takes its least value. Evaluating
the function there makes a separate rule for attainment unnecessary. The same
operation selects a witness whenever a represented test has a solution.

The [decoder](proof/decoder/) uses 81 states for 99 distinct internal subtrees
and one state for comparison. Together with 93 states from the NF130 interpreter,
this gives 175 working states, down from 242.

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

The [build log](proof/verification.log) covers 147 Lean modules. The
[dependency audit](proof/audit.log) includes an additional kernel replay of
12 selected modules. The [mutation tests](proof/negative.log) check that Lean
rejects a changed transition and a changed program symbol. The [finite replay](proof/replay.log)
checks 431,502 startup steps and 5,296 controller phases.

The [original archive](NF_SO_LO_175_Lean.zip) contains the proof sources,
the table, the note and the [reproducible search](proof/search/repeat.sh).
