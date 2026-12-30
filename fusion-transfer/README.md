# One fewer state in eight Fusion machines

R. Gutin · 30 December 2026

The controller used for NF, NF + AxCount and NF + CS transfers to several other proof searches. One change to the interpreter removes a working state in each of the eight tables below. Every formula and the order of the formulas stay the same. In each case the revised table reaches its starting register configuration **44,900 steps earlier** than the original reference table.

| Program | Original → new | Rows | Symbols | Startup steps | Lean theorem |
|---|---:|---:|---:|---:|---|
| Peano arithmetic | 140 → [139](machines/PA139/machine.tm) | 8 | 133 | 387,606 | [verified139](models/PA139/Converse.lean) |
| Second-order arithmetic | 139 → [138](machines/Z2_138/machine.tm) | 7 | 129 | 387,606 | [verified138](models/Z2_138/Converse.lean) |
| Zermelo–Fraenkel set theory | 143 → [142](machines/ZF142/machine.tm) | 7 | 155 | 391,582 | [verified142](models/ZF142/Converse.lean) |
| Laver table program | 162 → [161](machines/LT161/machine.tm) | 11 | 217 | 387,606 | [blank_popwip](full/POPWIP.lean) |
| NF + SO + LO point algebra | 173 → [172](machines/SOLO172/machine.tm) | 12 | 292 | 386,602 | [verified172](models/SOLO172/Conclusion.lean) |
| Zermelo set theory, earlier program | 150 → [149](machines/Z149/machine.tm) | 8 | 192 | 388,600 | [verified149](models/Z149/Converse.lean) |
| Second-order arithmetic, earlier program | 141 → [140](machines/Z2_140/machine.tm) | 8 | 139 | 393,570 | [verified140](models/Z2_140/Converse.lean) |
| Zermelo–Fraenkel, earlier program | 145 → [144](machines/ZF144/machine.tm) | 8 | 165 | 391,582 | [verified144](models/ZF144/Converse.lean) |

The counts are upper bounds. The last three rows test the same construction on earlier programs. In particular, [Lokesh’s 147-state Z machine](https://github.com/Lokesh-0110/busy-beaver-records/tree/b011737359dd73ba47c4e970b1061756102a0c3a/z-bb147) is smaller than Z149.

## What the proofs establish

The tape is binary, blank and infinite in both directions. The head starts at the origin in state 0. An input line lists state, symbol read, symbol written, direction and next state. State numbers run from 0 through $n-1$, with a separate halt state $n$. The only halting instruction is `44 0 0 L n`.

For every table, [FusionSearch.verified](full/templates/Verify.lean) checks the two input files, the state count, the single halt edge, graph accessibility and the equivalence between blank-tape halting and generation of 2 by the program. Graph accessibility allows arbitrary input symbols on a path. [FusionSequents.blank_popwip](full/POPWIP.lean) identifies halting with a finite derivation of the sequent $\vdash 0\sim1$.

* **PA, Z₂, ZF and Z.** The model proofs link the literal machine to a finite refutation in the specified theory. They also prove nonhalting in Lean's foundations and construct a model of the theory from nonhalting. Z₂ uses two-sorted first-order syntax with comprehension. A proof of independence inside a weaker base theory would require a further formalization.
* **LT161.** Lean reaches the eleven-row calculus. For the proposed connection with unbounded first-row periods of classical Laver tables, see [LT162](../lt-bb162/). The weak-base arguments involving PRA, EFA and $\mathrm{I}\Sigma_1+\mathrm{LT}$ remain outside this theorem.
* **SOLO172.** Lean equates nonhalting with existence of [a realization of the point algebra](models/SOLO172/Upper.lean). The comparison with NF + Small Ordinals + Large Ordinals uses the [earlier paper arguments](../nf-so-lo-bb173/). This release makes no formal claim equating the machine with consistency of that theory.

[OpenTuring verification](openturing/) checks the eight tables again with a separate packed-tape interpreter. The unbounded proofs use OpenTuring’s startup certificates directly. The same verifier proves that the attempted 146-state Z patch runs forever.

## Why the transfer works

The key issue is which proofs the machine will eventually try. Suppose the number stored under the stack is $n+1=6$, and the top and unconsumed cursor at reset are $t=3$ and $r=0$. The old reset discards the 3. The new reset gives $n'=9$ while the next cursor is still $w'=6$. Merely counting upward no longer proves that every proof script will occur.

The [proof guide](Proof.md) explains how a padded encoding forces the new search to reach each prescribed script. The controller can then omit the loop that cleared the top. The comparison uses a second simplification that leaves its result unchanged. Together they remove three reachable register instructions and free one binary state.

**The 147-state Z machine gives a counterexample to a blind transfer.** All 3,845 controller phases check out at the intended entry. But after exactly 434 transitions from blank, the patched table is in state 29 at cell 4, with no ones from there to the right. States 29 and 30 alternate forever while moving right. [Drift.lean](rejected/Z147/Drift.lean) proves this for all subsequent times. The verifier builds the failed table temporarily. This rules out only this particular transfer.

## Reproduction

Use Python 3.10 or newer with assertions enabled and Lean 4.35.0 with `leanchecker` on the path. Run these commands in this directory.

```sh
sha256sum -c SHA256SUMS
python3 -B full/transfer.py
python3 -B full/crosscheck.py
python3 -B full/rejected.py
JOBS=4 python3 -B full/build.py --out build
```

To check a single case, use e.g. `JOBS=4 python3 -B full/build.py --out another-build Z2_138`. Each case needs a fresh output directory. The [logs](logs/) record the runs. The proof generator rebuilds the Lean files from the two literal inputs. The normal build checks every module in Lean's kernel, audits dependencies, repeats selected machine checks with `leanchecker`, replays the model modules, and requires Lean to reject a changed transition and a changed program letter. Set `FULL_REPLAY=1` to replay every machine module again, including all startup and controller computations. No Mathlib is needed.

## Sources and credit

The machine design builds on Andrew J. Wade's register-machine work. The [Fusion implementation](../fusion/), the [NF + CS controller proof](../nf-fiber-bb142/), [NF129](../nf-bb129/) and [AxCount135](../nf-axcount-bb135/) provide the common machinery. The [OpenTuring comparison](../openturing-machines/) explains the separate acceleration of state 5. The new reset can change the order of proof attempts. The timing comparison above ends at startup.

Lokesh supplied the shorter seven-row programs, layouts and model arguments for [the 139-state Z₂ machine](https://github.com/Lokesh-0110/busy-beaver-records/tree/b011737359dd73ba47c4e970b1061756102a0c3a/z2-bb139) and [ZF143](https://github.com/Lokesh-0110/busy-beaver-records/tree/b011737359dd73ba47c4e970b1061756102a0c3a/zf-bb143), as well as the Z147 comparison case. The generator adapts the Fusion proof templates in those archives. The remaining inputs come from [R. Gutin’s notes at 6a62fe2](https://github.com/wlad-svennik/notes/tree/6a62fe28c78bd6be2d929f842409b42dccfc2e1a), including [Z150](../z-bb150/), LT162 and the NF + SO + LO archive. LT162 builds on E. Glazer's [LT164](https://github.com/elliotglazer/busy-beaver/tree/2c0f7ee79d7db21385360dde2bff2daa8ef43c1f/research-notes/lt164-20261219). Each directory under [machines](machines/) contains the original table as `reference.tm`, the unaltered `word.txt` and the smaller `machine.tm`.
