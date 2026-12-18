# NF + Cantorian Sets in 147 states

**R. Gutin · 18 December 2026**

The [fast machine](NFCS147_Fast.tm) and the [earlier machine](NFCS147.tm) each use 147 working states, two symbols and 294 transitions. Both start in state 0 on a completely blank two-way infinite tape. The sole halt transition is `44 0 0 L 147`. State 147 is the separate halt label.

Each machine halts if and only if **NF plus full Cantorian Sets proves a contradiction**. The axiom says every Cantorian set is strongly Cantorian. These tables save two working states relative to the [149-state release](../nf-cs-bb149/).

| Table | Steps to the same startup configuration | Final Lean theorem | Verification record |
|---|---:|---|---|
| [Fast](NFCS147_Fast.tm) | 429,674 | [fast147_finite_mahlo](NFCS147_Fast_Lean/proof/FiniteMahlo147.lean) | [Fast log](NFCS147_Fast_Lean/checks/fast-finite-endpoint.txt) |
| [Earlier](NFCS147.tm) | 431,118 | [earlier147_finite_mahlo](NFCS147_Fast_Lean/earlier/FiniteMahlo147.lean) | [Earlier log](NFCS147_Fast_Lean/checks/earlier-finite-endpoint.txt) |

The fast table reaches the same state, tape and head position 1,444 steps sooner. The halting theorems apply to runs of arbitrary length.

## Finite Mahlo transfer

Let T(n) be ZFC with the single additional axiom that an n-Mahlo cardinal exists. Level 0 means inaccessible. The full scheme adds a sentence for each natural number n. Lean verifies both directions of the following statements for each table.

- It halts on the blank tape if and only if T(n) proves a contradiction for some n.
- It runs forever if and only if T(n) is consistent for every n.

The [finite-level proof](NFCS147_Fast_Lean/proof/FiniteLevels147.lean) works for any sentence. Each derivation uses only finitely many Mahlo axioms, and the largest level used proves all lower ones. The [machine proof](NFCS147_Fast_Lean/proof/EndToEnd.lean) connects the full scheme to the literal binary table. These results leave consistency open. The separate [EFA numerical-independence argument](../nf-efa-bounds-20261214/) concerns the earlier 149-state machine.

## Verify

[Download the complete verification archive](NFCS147_Fast_Lean.zip) or [browse the identical sources, manifests and logs](NFCS147_Fast_Lean/). Lean 4.35.0 and leanchecker passed for both tables. Each final theorem has 502 local modules in its import closure and uses only `propext`, `Classical.choice` and `Quot.sound`. The [exact file equality](NFCS147_Fast_Lean/proof/File147.lean) uses no axioms.

From this directory in a checkout, verify the downloads and the full source manifest. Run the two proof replays with Python 3.11 or later and the pinned Lean toolchain.

```sh
sha256sum -c SHA256SUMS
cd NFCS147_Fast_Lean
sha256sum -c SHA256SUMS
python3 -B reproduce.py --target FiniteMahlo147 --out fast-mahlo --jobs 3
python3 -B reproduce.py --earlier --target FiniteMahlo147 --out earlier-mahlo --jobs 3
```

If using the ZIP alone, extract it and start at the `cd` command. The [verification guide](NFCS147_Fast_Lean/README.md) also gives a shorter replay using only Lean's standard library.

The construction is by R. Gutin. The companion NF paper is by R. Gutin and E. Glazer. The reduction and verification used AI assistance.
