# ZF Fusion in 148 states

R. Gutin · 21 December 2026

[Transition table](ZF_Fusion_148.tm) · [Paper](ZF_Fusion_148.pdf) · [Eight rows](verification/word.txt) · [Check results](verification/checks.log) · [Verification archive](ZF_Fusion_148_Verification.zip)

This binary machine halts on the blank tape exactly when ZF has a finite refutation. It saves two working states over [ZF Fusion 150](../zf-bb150/). Start in state 0 on an all-zero tape. State 148 halts.

The preimage rule from [PA 144](../pa-bb144/) and [Z₂ 145](../z2-bb145/) also gives first projection. This replaces two rules totalling 22 postfix symbols with one 16-symbol rule. The ZF equation for Collection and Power Set remains intact up to reversal. The resulting 152-symbol program uses 93 fixed states, 54 decoder states and one comparison state.

The [paper](ZF_Fusion_148.pdf) gives both directions of the mathematical equivalence. Two finite checks cover the implementation. The [Lean proof for ZF 150](../zf-bb150/proof/) applies to that earlier table. There is no end-to-end Lean proof for this release.

## Reproduce

Run from this directory with Python 3.10 or later.

```sh
sha256sum -c SHA256SUMS
cmp ZF_Fusion_148.tm verification/machine.tm
sh verification/verify.sh
```

The [verification directory](verification/) includes the rule comparison, [LaTeX source](verification/ZF_Fusion_148.tex), assembly, two checkers and searches. The additional deletion and pair-merging searches found no 147-state table. Minimality remains open.
