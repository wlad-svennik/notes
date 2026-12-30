# Pure NF in 129 working states

R. Gutin · 30 December 2026

The [binary machine](machine.tm) halts from a blank tape if and only if Quine’s New Foundations alone proves a contradiction. Lean 4.35.0 checks both directions for the exact accelerated table.

| Declaration in [EndToEnd.lean](proof/EndToEnd.lean) | Conclusion |
| --- | --- |
| `PureMachine.file129` | Byte-for-byte file round trip, state count, valid table, unique halt edge, graph accessibility and both equivalences |
| `PureMachine.blank_halts_iff_nf_refutes` | Halting iff `𝗡𝗙 ⊢ ⊥` |
| `PureMachine.blank_nonhalting_iff_consistent` | Nonhalting iff `𝗡𝗙` is consistent |

This result leaves the outcome of the run open. It gives an upper bound on the required state count. Minimality remains open.

## The machine

Start in state 0 on a doubly infinite tape of zeros. Each line lists the state, symbol read, symbol written, move and destination. States 0 through 128 are working states. The sole halt edge is `44 0 0 L 129`. All states are reachable in the transition graph when either symbol can be read. This is a graph property, independent of which states the blank-tape run actually visits.

The SHA-256 digest is `5d1560893ee375031fc28e2aa801555e3218ab1c8bc78f73a71825e8b231f983`.

## Where the state was saved

The [previous release](../nf-bb130/) used 130 states. The [word](word.txt) still has 108 postfix symbols in six rows. The new controller shares the comparison and reset routines used by [NF+CS 142](../nf-fiber-bb142/). The two successor sites require separate paths. On zero, old state 80 writes one and moves right to 53, while old state 97 keeps zero and moves left to 125. After the edits no transition enters 93. Old label 129 takes its place.

The OpenTuring shortcut sends state 5 on one left to state 2, writing one. This reduces startup from 432,108 to 387,810 steps. [Reconstruction](reconstruct.py) applies all changes to [the predecessor](reference130.tm). Lean reads [the new table](proof/machine.tm) directly and checks the whole run starting at the blank tape.

[Startup](proof/Startup.lean) certifies the finite prefix. [Closed](proof/Closed.lean) checks the controller against the register graph. There are 1,642 active register instructions. Three unused labels, 2, 1572 and 1644, duplicate the test at 1568 so that the other proof addresses stay fixed. The checker verifies all 1,645 labels.

## Why no proof gets skipped

The changed reset allows the former stack top to increase the next sentinel. This requires an argument that the cursor still reaches an encoding of every script. See the [interval argument](../nf-fiber-bb142/Reset.md) for the general method. In this machine the last padding command places G and D at the front of the stack. [TinyCache142](proof/TinyCache142.lean) establishes the required bounds for these particular rows. [Epoch142](proof/Epoch142.lean) verifies the recurrence, and [Late133](proof/Late133.lean) proves coverage and soundness. [Numerical](proof/Numerical.lean) connects generation of code 2 to halting for the literal table.

The target is the first-order theory of extensionality and stratified comprehension. [PureNF](proof/PureNF.lean) identifies generation of code 2 with refutability of this theory. The witness and the order of the six rules are unchanged from the [130-state calculus](../nf-bb130/SEQUENTS.md).

## Reproduction

Use Python 3.11 or newer and Lean 4.35.0. From this directory run

```sh
sha256sum -c SHA256SUMS
python3 -B reconstruct.py
python3 -B reproduce.py --target EndToEnd --jobs 2 --out build-full
```

The full build checks 282 local modules including its endpoint. Dependencies are pinned by the support archive. The full build can take hours. Add `--prepared` when the required Mathlib environment is already on `LEAN_PATH`. To check only the machine, its serialization and its equivalence to the arithmetic calculus using the Lean distribution, run

```sh
python3 -B reproduce.py --target Numerical --jobs 2 --out build-machine
```

Each build uses a fresh output directory. The script validates both manifests, installs the common [HostTerm](tower/HostTerm.lean) from the NF+CS 142 release and overlays the machine proof sources. Historical numbers in module names identify shared lemmas. The [verification log](replay.log) records the checks for this release. The machine and logic sources are included here.

The earlier [NF132 release](https://github.com/elliotglazer/busy-beaver/tree/0a48d27d6ff5535919a567d3fdd8f3d33e9c9f1b/research-notes/nf132-20261210) supplied the six-rule framework. The companion NF paper is by R. Gutin and E. Glazer. AI assistance was used for construction and verification.
