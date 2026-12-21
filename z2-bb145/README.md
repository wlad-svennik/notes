# Z₂ Fusion in 145 states

R. Gutin · 21 December 2026

[Transition table](Z2_Fusion_145.tm) · [Paper](Z2_Fusion_145.pdf) · [Mathematical proof](verification/Transfer.md) · [Check results](verification/checks.log) · [PA and Z₂ archive](Fusion_Arithmetic_Checks.zip)

This binary machine halts on the blank tape exactly when full two-sorted second-order arithmetic has a finite refutation. It saves nine working states over [Z₂ 154](../z2-bb154/). The [139-symbol program](verification/word.txt) needs 93 fixed states, 51 decoder states and one comparison state. Start in state 0 on an all-zero tape. State 145 halts.

Seven of its eight rows are identical to [PA Fusion 144](../pa-bb144/). The third row gives preimages and first projection. Only the sixth row changes. It supplies a code for each definable subset of a bounded domain without putting all those codes in a common bound.

The [logical transfer](verification/Transfer.md), [enumeration proof](verification/Bridge.md) and [register argument](verification/Unary.md) are written arguments. Two finite checks cover the implementation. The [Lean certificate for Z₂ 154](../z2-bb154/proof/) applies to that earlier machine. There is no end-to-end Lean proof for this release.

## Reproduce

Run from this directory with Python 3.10 or later. The comparison uses the adjacent PA directory.

```sh
sha256sum -c SHA256SUMS
cmp Z2_Fusion_145.tm verification/machine.tm
sh verification/verify.sh
python3 -B compare.py
```

The [LaTeX source](verification/Z2_Fusion_145.tex) and [optional C++ search](verification/search/reproduce.sh) accompany the machine. The ZIP contains both arithmetic machines and their checks. Extract it and run `sh check.sh` from its Fusion_Arithmetic directory.
