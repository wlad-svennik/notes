# NF + AxCount in 134 working states

R. Gutin · 30 December 2026

The [binary machine](machine.tm) halts from a blank tape if and only if New Foundations with Rosser’s full Axiom of Counting proves a contradiction. Lean 4.35.0 checks both directions for the exact transition file. The construction gives an upper bound. It leaves the outcome of this run and the minimum possible state count open.

| Declaration in [EndToEnd.lean](proof/EndToEnd.lean) | Conclusion |
| --- | --- |
| `CountingMachine.file134` | Byte-for-byte file round trip, state count, valid table, unique halt edge, graph accessibility and both equivalences |
| `CountingMachine.blank_halts_iff_counting_refutes` | Halting iff `𝗡𝗙𝗖 ⊢ ⊥` |
| `CountingMachine.blank_nonhalting_iff_consistent` | Nonhalting iff `𝗡𝗙𝗖` is consistent |

[Search and OpenTuring replay](replay/) · [Lean verification log](replay.log) · [Packed machine proof](replay/openturing134/Verified134.lean) · [Previous 135-state machine](../nf-axcount-bb135/)

## The machine

Start in state 0 on a doubly infinite tape of zeros. Each line lists the state, symbol read, symbol written, move and destination. States 0 through 133 are working states. The sole halt edge is `44 0 0 L 134`. Graph accessibility allows either symbol at each state. It says nothing about which states the blank-tape run visits.

The SHA-256 digest of the file is `aecc2dc9e7d4bddfad9a2c591910fe7a171128ba46ebb2f8e86ed2e49ae3d840`.

## How the reduction works

The [135-state predecessor](reference135.tm) used a 127-symbol word. In the new [130-symbol word](word.txt), the generator row uses the product `b c` in place of a free argument and names the generator by `F J`. The repeated postfix string `BC*` helps the decoder share states. The order of the seven rows is now L, G, U, K, D, F, X. The fixed part has 92 states and the decoder falls from 43 to 42 states.

Why is the more restricted generator sufficient? For any required positive argument `d`, take `b = K d`. The constant law gives `(K d) c = d`. Both congruences needed to transport the equation are proved before the generator is used. [Calculus.md](Calculus.md) gives the equation, the change to the counting argument and the relevant proof modules.

[Reconstruction](reconstruct.py) installs the [decoder layout](decoder.layout) on the predecessor, retargets the halt edge and compares every byte. It checks the controller using [controller.py](controller.py). The Lean proof independently reads the literal file.

## What the proof checks

[Startup](proof/Startup.lean) certifies the first 385,830 blank-tape steps. The machine uses the same startup shortcut as the 135-state machine. [Ready133](proof/Ready133.lean) checks that none of the 70 values inspected in the initial drain triggers the halt test. [Closed](proof/Closed.lean) checks the controller against every label of the [register graph](proof/Image.lean). There are 1,883 active instructions. The three spare labels 2, 1813 and 1885 duplicate the test at 1809, giving 1,886 checked labels.

The reset can increase the next sentinel by the previous stack top. The coverage proof controls this increase on an interval of encodings of the same proof script. The last padding command now exposes the F and D rows. [TinyCache142](proof/TinyCache142.lean) establishes the needed bounds for both. [Epoch142](proof/Epoch142.lean) checks the recurrence, [Late133](proof/Late133.lean) proves coverage and soundness, and [Numerical](proof/Numerical.lean) connects generation of code 2 to halting for this table.

[BuildChart](proof/BuildChart.lean) and [Chart](proof/Chart.lean) exclude generation of code 2 in a model. In the opposite direction, [Lower](proof/Lower.lean) and [CountingReadback](proof/CountingReadback.lean) recover consistency from failure to generate that code. [EndToEnd](proof/EndToEnd.lean) combines these arguments.

## Reproduction

Use Python 3.11 or newer and Lean 4.35.0. Run from this directory.

```sh
sha256sum -c SHA256SUMS
python3 -B reconstruct.py
python3 -B reproduce.py --target EndToEnd --jobs 2 --out build-full
```

The full build checks 358 local modules and needs the pinned Mathlib dependencies. It can take hours. Add `--prepared` if these dependencies are already available on `LEAN_PATH`. For a shorter check covering the literal table, serialization, startup and equivalence to the arithmetic calculus, use the following command with the Lean distribution alone.

```sh
python3 -B reproduce.py --target Numerical --jobs 2 --out build-machine
```

Each invocation requires a fresh output directory. The script validates both manifests, installs the common [HostTerm](tower/HostTerm.lean) and overlays the machine proof sources on the included support archive. Historical numbers in module names identify shared lemmas. [CheckWord](CheckWord.lean) verifies the exact text of the seven rows. The [verification log](replay.log) records the checks for this release.

This work builds on the [135-state proof](https://github.com/wlad-svennik/notes/tree/f9ffdbbe8c60a01fc62a23a5e09e2f76bc82cd4b/nf-axcount-bb135). AI assistance was used for construction and verification.

## Separate experiment with one numeric field

[SingleField.lean](research/SingleField.lean) proves that the restricted command set can detect exactly the same contradiction code in the arithmetic proof calculus. The 134-state table above still uses two numeric fields. See the [experiment notes](research/README.md) for the precise statement and how to check it.
