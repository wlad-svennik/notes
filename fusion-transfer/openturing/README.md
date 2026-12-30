# OpenTuring verification of the eight Fusion transfers

R. Gutin · 30 December 2026

OpenTuring replays **3,114,754 transitions** across the eight published machines. In each case it starts from the blank tape and proves the exact configuration needed by the register-machine proof. The proof continues from there and characterizes halting for **arbitrary run lengths**.

| Machine | Transitions to entry | What the unbounded theorem gives | Lean report |
|---|---:|---|---|
| [PA139](../machines/PA139/machine.tm) | 387,606 | Halting iff PA has a refutation | [PA139](results/PA139.txt) |
| [Z₂, 138](../machines/Z2_138/machine.tm) | 387,606 | Halting iff two-sorted Z₂ has a refutation | [Z2_138](results/Z2_138.txt) |
| [ZF142](../machines/ZF142/machine.tm) | 391,582 | Halting iff ZF has a refutation | [ZF142](results/ZF142.txt) |
| [LT161](../machines/LT161/machine.tm) | 387,606 | Halting iff the eleven-row calculus derives the target sequent | [LT161](results/LT161.txt) |
| [SOLO172](../machines/SOLO172/machine.tm) | 386,602 | Nonhalting iff the point algebra has a realization | [SOLO172](results/SOLO172.txt) |
| [Z149](../machines/Z149/machine.tm) | 388,600 | Halting iff Zermelo set theory has a refutation | [Z149](results/Z149.txt) |
| [Z₂, 140](../machines/Z2_140/machine.tm) | 393,570 | Halting iff two-sorted Z₂ has a refutation | [Z2_140](results/Z2_140.txt) |
| [ZF144](../machines/ZF144/machine.tm) | 391,582 | Halting iff ZF has a refutation | [ZF144](results/ZF144.txt) |

For the six arithmetic and set-theory tables, [the final theorems](Theory.lean.in) also give nonhalting in Lean's foundations and an equivalence between nonhalting and the existence of a model. These are semantic arguments. For example, in [PA139](../models/PA139/Converse.lean) the implication from halting to refutation uses the ambient proof of nonhalting. This leaves separate questions of proof translation and formalization in weak base theories. Z₂ uses the repository's two-sorted first-order syntax with comprehension. The Laver-period interpretation of LT161 and the comparison of SOLO172 with NF + SO + LO remain outside these Lean statements.

## Where the replay enters the proof

1. [OTLiteral](OTLiteral.lean.in) checks the exact file bytes, working-state count, canonical representation and unique halt row. [OTMutation](OTMutation.lean.in) proves that toggling the first write bit gives a different file from the one rendered by the machine.
2. [OTReplay](OTReplay.lean.in) uses OpenTuring's `replay_segment 128 balanced`. The proposed endpoint is built from the register layout. Lean checks the entire tape and the state, including all 587 significant bits of the left part and the right part encoded by 9891. The endpoint is live in state 127.
3. The two table encodings put the write and direction bits in opposite orders. [OTMatch](OTMatch.lean.in) checks all rows against the independent Fusion parser. [The bridge](../../openturing-machines/TenMachines/Bridge.lean) then identifies halting under the two step conventions, including the final write and move.
4. OpenTuring measures tape positions relative to the head. [Origin](Origin.lean.in) uses the replay to prove that the Fusion run reaches the required layout at some absolute head position. The continuation works at every position. This build omits the original Fusion startup trace entirely.
5. [OTFinal](OTFinal.lean.in) combines the literal file, checkpoint and equivalences to generation of 2 and to a finite sequent derivation. The theory and [point-algebra](Point.lean.in) corollaries use the existing model proofs. The replay and row checks use no axioms. For the unbounded results the audit permits only `propext`, `Classical.choice` and `Quot.sound`.

## A failed transfer

The same patch applied to the separate 147-state Z machine produces a 146-state table. OpenTuring reaches state 29 after 434 transitions with a blank right half-tape. On zero, states 29 and 30 each write zero, move right and switch to the other state. [OTDrift](OTDrift.lean.in) proves that this persists forever and rules out halting. This rejects that patch alone, leaving the original 147-state table untouched. See the [kernel report](results/Rejected.txt).

## Reproduction

From the `fusion-transfer` directory of the notes repository, use Python 3.10 or newer, Lean 4.35.0 and its `leanchecker` on the path. Use a fresh output directory on a filesystem supporting symbolic links.

```sh
sha256sum -c SHA256SUMS
python3 -B openturing/verify.py --jobs 4 --out build/ot PA139 Z2_138 ZF142
python3 -B openturing/verify.py --out build/drift Rejected
```

Omit the case names to build all nine checks. Each case builds in a separate directory. The output includes the generated sources, module logs and a `result.txt` report. The Lean kernel checks every compiled module. A separate `leanchecker` pass replays the common modules, startup, selected links in the controller proof, every model module and the final theorems. The reports list the repeated checks by module.

This uses James Chang's [OpenTuring](https://github.com/jamesyc/OpenTuring/tree/a7c69d95ed063587a2d5d934a70c5a40b7faa0a6) as [vendored in this repository](../../openturing-machines/OpenTuring/) under the [MIT license](../../openturing-machines/OpenTuring/LICENSE), along with the existing TenMachines adapter. See the [source notes](../README.md#sources-and-credit) for the Fusion programs and earlier work.
