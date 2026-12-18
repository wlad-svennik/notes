# NF + Rosser's Axiom of Counting in 138 states

**R. Gutin · 18 December 2026**

[Download the optimized table](NF_AxCount_138_Optimized.tm) · [Lean theorem](verification/Audit138.lean) · [Verification log](checks/replay.log)

Starting in state 0 on an all-zero, two-way infinite tape, this binary machine **halts if and only if NF with full Rosser Counting proves a contradiction**. Counting asserts that T(n) = n for every internal natural number. This equivalence leaves the consistency question open.

States 0–137 are working states. Each of the 276 lines gives the state, read bit, write bit, direction and next state. The sole transition to the halt label is `44 0 0 L 138`. All working states are reachable in the transition graph. The proof makes no claim that the blank run visits every state.

Layout 55 saves three working states relative to the [141-state machine](../nf-axcount-bb141/). Its [seven rows](Logic.md) use 130 letters. The [constructor](construction/reconstruct.py) retains 93 states and joins 13 pairs among 58 decoder nodes, giving 93 + 58 − 13 = 138. Minimality remains open.

## What was checked

- [Binary tape semantics](proof/BinaryTM.lean) and [simulation](proof/Numerical.lean) connect halting to the generation of code 2. The [first-order proof](proof/EndToEnd.lean) identifies this event with refutation of NF + AxCount.
- A [clean build](checks/clean.log) compiled 352 modules with Lean 4.35.0 using the pinned Mathlib dependencies. The [literal table](verification/Literal138.lean) and [final theorems](verification/Audit138.lean) passed [leanchecker](checks/rebuild.log). A separate [serialization proof](verification/File138.lean) establishes equality with the entire downloadable table [without axioms](checks/filename.log).
- The fresh export matched the original byte for byte. Lean's kernel accepted it from an empty environment. Nanoda checked 27,577 declarations. The axiom list contains only `propext`, `Classical.choice` and `Quot.sound`. [All 276 actions](checks/roundtrip.log) extracted from the export match the machine.
- [Finite tests](checks/finite.json) cover the 434,088-step startup and 2,736 controller phases. The [sensitivity test](checks/sensitivity.log) detected all 828 single-entry mutations.

## Replay

Run from this directory with Python 3.11 or later. The first checks require no Lean installation.

```sh
sha256sum -c SHA256SUMS
cmp NF_AxCount_138_Optimized.tm proof/machine.tm
python3 -B construction/reconstruct.py
python3 -B proof/standalone.py
cat verification/export/certificate.ndjson.xz.* | xz -dc > verification/certificate.ndjson
(cd verification && sha256sum -c certificate.sha256)
python3 -B verification/read_table.py
```

The certificate is split into seven compressed parts. Once restored, replay it with Lean 4.35.0 and leanchecker. The second command uses the independent Nanoda checker with `nanoda_bin` on PATH. Neither replay needs Mathlib.

```sh
python3 -B verification/check_certificate.py --checker kernel
python3 -B verification/check_certificate.py --checker nanoda
```

For a fresh source build use Lean 4.35.0, Lake and leanexport. The shared source archive contains the definitions of NF and Counting in `lean/NFTheories.lean` and `lean/CountAxioms.lean`. Lake downloads the pinned Mathlib dependencies. Use fresh output directories.

```sh
python3 -B reproduce.py --target EndToEnd --out build-full --jobs 4
python3 -B verification/rebuild.py build-full/NF_CS_Full_Lean repeat-audit
python3 -B verification/read_table.py repeat-audit/certificate.ndjson
python3 -B verification/check_certificate.py --export repeat-audit/certificate.ndjson
```

The machine and reductions are by R. Gutin. The companion NF paper is by R. Gutin and E. Glazer. The reduction and verification used AI assistance.
