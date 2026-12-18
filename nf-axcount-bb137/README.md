# NF + AxCount in 137 working states

R. Gutin · 18 December 2026

[The binary machine](machine.tm) halts from a blank tape if and only if NF with the full Rosser Axiom of Counting proves a contradiction. Lean 4.35.0 checked both directions in [EndToEnd.lean](proof/EndToEnd.lean). The key results are `CountingMachine.checked_machine` and `CountingMachine.blank_nonhalting_iff_consistent`.

## How the reduction works

The [seven rows](word.txt) have 126 postfix symbols. Write $J$ for the interpretation of label 0 and $F$ for label 1. The generator is $g=FJ$. The generator applies F to the zero label J. The two arguments of the deep test occur in reverse order, so this proof includes a separate congruence and saturation argument.

The counting row says $F(Fx)J=Fx$. On the range of $F$, right application to $J$ undoes $F$. The [range argument](proof/Gap.lean) shows that the restriction of $F$ to its range misses a point. [Lower.lean](proof/Lower.lean) supplies the required identities in the quotient. [CountingReadback.lean](proof/CountingReadback.lean) uses that injection to obtain consistency of the set theory.

For the converse, [BuildChart.lean](proof/BuildChart.lean) constructs an application operation in a model of NF + AxCount. Its selector and counting function satisfy both $FF=g$ and $FJ=g$. [Chart.lean](proof/Chart.lean) verifies the interpretation for this particular program. [Numerical.lean](proof/Numerical.lean) connects generation of code 2 to the blank-tape run.

This result establishes a reduction. It gives neither an unconditional nonhalting proof nor a minimality result.

## Machine and verification

State 0 is the start, labels 0 through 136 are working states, and 137 is the halt label. Each line of [machine.tm](machine.tm) gives the current state, read symbol, write symbol, motion and next state. The tape is two-way infinite and starts entirely zero.

[The source build](replay.log) used Lean 4.35.0 and leanchecker with the pinned Mathlib dependencies already available. The printed endpoint axioms are `propext`, `Classical.choice` and `Quot.sound`. Lean also [checks the exact table and word](word.log) by definitional equality. [Serialize.lean](proof/Serialize.lean) compares the rendered table to the full file, including line endings. [CheckWord.lean](CheckWord.lean) compares the row order and every postfix symbol. The build checks that the table here is identical to the copy included by Lean.

The SHA-256 of the binary machine file is `9071ac6aea752dc2ee51a09c6128b0b3f80eb1326f68da350a33ee7aead70425`.

## Reproduce

Use Python 3.11 or newer, Lean 4.35.0, leanchecker and Lake. Run the following in this directory. Use an unused output directory each time. The full build obtains the pinned Mathlib sources and cache through Lake. The shared archive contains the formal theories and background lemmas.

```sh
sha256sum -c SHA256SUMS
python3 -B reproduce.py --jobs 3 --out build-full
```

With the pinned dependencies already on `LEAN_PATH`, add `--prepared`. For the machine-to-program equivalence and file checks alone, use the following command without Mathlib.

```sh
python3 -B reproduce.py --target Numerical --jobs 3 --out build-numerical
```

The machine and reduction are by R. Gutin. The companion NF paper is by R. Gutin and E. Glazer. The construction and verification used AI assistance.
