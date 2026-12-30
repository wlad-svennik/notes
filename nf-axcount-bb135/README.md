# NF + AxCount in 135 working states

R. Gutin · 30 December 2026

The [binary machine](machine.tm) halts from a blank tape if and only if New Foundations with Rosser’s full Axiom of Counting proves a contradiction. Lean 4.35.0 checks both directions for the exact accelerated table.

| Declaration in [EndToEnd.lean](proof/EndToEnd.lean) | Conclusion |
| --- | --- |
| `CountingMachine.file135` | Byte-for-byte file round trip, state count, valid table, unique halt edge, graph accessibility and both equivalences |
| `CountingMachine.blank_halts_iff_counting_refutes` | Halting iff `𝗡𝗙𝗖 ⊢ ⊥` |
| `CountingMachine.blank_nonhalting_iff_consistent` | Nonhalting iff `𝗡𝗙𝗖` is consistent |

This result leaves the outcome of the run open. It gives an upper bound on the required state count. Minimality remains open.

## The machine

Start in state 0 on a doubly infinite tape of zeros. Each line lists the state, symbol read, symbol written, move and destination. States 0 through 134 are working states. The sole halt edge is `44 0 0 L 135`. All states are reachable in the transition graph when either symbol can be read. This is a graph property, independent of which states the blank-tape run actually visits.

The SHA-256 digest is `70fa59a811cf45846712f32e20d1b293b067f101850f9c5e0aeda5e23ebd6f47`.

## Where the state was saved

The [previous release](../nf-axcount-bb136/) used 136 states. The [word](word.txt) still has 127 postfix symbols in seven rows. The new controller shares the comparison and reset routines used by [NF+CS 142](../nf-fiber-bb142/). The two successor sites require separate paths. On zero, old state 72 writes one and moves right to 53, while old state 90 keeps zero and moves left to 125. After the edits no transition enters 93. Old label 135 takes its place.

The OpenTuring shortcut sends state 5 on one left to state 2, writing one. This reduces startup from 430,128 to 385,830 steps. [Reconstruction](reconstruct.py) applies all changes to [the predecessor](reference136.tm). Lean reads [the new table](proof/machine.tm) directly and checks the whole run starting at the blank tape.

[Startup](proof/Startup.lean) certifies the finite prefix. [Closed](proof/Closed.lean) checks the controller against the register graph. There are 1,820 active register instructions. Three unused labels, 2, 1750 and 1822, duplicate the test at 1746 so that the other proof addresses stay fixed. The checker verifies all 1,823 labels.

## Why no proof gets skipped

The changed reset allows the former stack top to increase the next sentinel. This requires an argument that the cursor still reaches an encoding of every script. See the [interval argument](../nf-fiber-bb142/Reset.md) for the general method. In this machine the last padding command places G and D at the front of the stack. [TinyCache142](proof/TinyCache142.lean) establishes the required bounds for these particular rows. [Epoch142](proof/Epoch142.lean) verifies the recurrence, and [Late133](proof/Late133.lean) proves coverage and soundness. [Numerical](proof/Numerical.lean) connects generation of code 2 to halting for the literal table.

The target is the first-order theory NF with the full counting axiom. [BuildChart](proof/BuildChart.lean) and [Chart](proof/Chart.lean) exclude generation of code 2 in a model. In the other direction, [Lower](proof/Lower.lean) and [CountingReadback](proof/CountingReadback.lean) recover consistency from failure to generate that code.

## Reproduction

Use Python 3.11 or newer and Lean 4.35.0. From this directory run

```sh
sha256sum -c SHA256SUMS
python3 -B reconstruct.py
python3 -B reproduce.py --target EndToEnd --jobs 2 --out build-full
```

The full build checks 358 local modules including its endpoint. Dependencies are pinned by the support archive. The full build can take hours. Add `--prepared` when the required Mathlib environment is already on `LEAN_PATH`. To check only the machine, its serialization and its equivalence to the arithmetic calculus using the Lean distribution, run

```sh
python3 -B reproduce.py --target Numerical --jobs 2 --out build-machine
```

Each build uses a fresh output directory. The script validates both manifests, installs the common [HostTerm](tower/HostTerm.lean) from the NF+CS 142 release and overlays the machine proof sources. Historical numbers in module names identify shared lemmas. The [verification log](replay.log) records the checks for this release. The machine and logic sources are included here.

The logical reduction uses the counting interpretation from the 136-state release. AI assistance was used for construction and verification.
