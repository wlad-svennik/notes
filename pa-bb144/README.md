# PA Fusion in 144 states

R. Gutin · 21 December 2026

[Transition table](PA_Fusion_144.tm) · [Mathematical proof](verification/README.md) · [Eight rows](verification/word.txt) · [Check results](verification/results.log)

This binary machine searches for a refutation of first-order Peano arithmetic. It uses 144 working states, three more than the [141-state PA benchmark](https://github.com/elliotglazer/busy-beaver/blob/0a48d27d6ff5535919a567d3fdd8f3d33e9c9f1b/research-notes/December-11-bounds.md). Its purpose is to show how the [ZF Fusion calculus](../zf-bb150/) specializes to PA.

The third rule gives both preimages and first projection. The sixth rule uses finite-range tables to recover PA induction. The resulting 133-symbol program uses 93 fixed states, 50 decoder states and a comparison state. Start in state 0 on an all-zero tape. State 144 halts.

The model comparison, [enumeration proof](verification/Bridge.md) and [register argument](verification/Unary.md) are written proofs. Two finite checks cover the implementation. There is no end-to-end Lean proof for this release.

## Reproduce

Run from this directory with Python 3.10 or later.

```sh
sha256sum -c SHA256SUMS
cmp PA_Fusion_144.tm verification/machine.tm
sh verification/verify.sh
python3 -B verification/split_bound.py
```

The [optional C++ search](verification/search/reproduce.sh) reproduces the chosen layout.
