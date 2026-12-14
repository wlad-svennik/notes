# EFA numerical independence bounds for the NF family

**R. Gutin — 14 December 2026.** With AI assistance.

| Target theory | Prior EFA-based bound | Paper transfer |
|---|---:|---:|
| Pure NF | 132 | 130 |
| NF + full AxCount | 169 | 141 |
| NF + full CS | 180 | 149 |

- [Complete numerical transfer argument](NF_EFA_numerical_bounds.md).
- [Lean verification: theorem statements, source map and reproduction instructions](formal/README.md).
- [Machine-readable kernel-check receipt](formal/reports/verification.json).

The formal supplement provides 20 Lean source modules. For each published
machine, a literal blank-tape halt at time `t` yields a single natural-number
proof certificate below an explicit elementary bound. A total executable
checker validates the encoded derivation. The supplement also checks the
source-bound NF132/NF130 recoding, finite tester construction, extension
algebra and composition of the numerical-independence proof operations.

The paper targets `EFA + Con(T) ⊢ ∀b ¬Prov_T(⌜BB(k) ≤ numeral(b)⌝)`.
Its ordinary theory proof banks and internal arithmetic translations are
written mathematical inputs, as explained in the formal supplement's
[exact scope](formal/README.md#relation-to-the-numerical-independence-paper).
For ZFC with the entire finite Mahlo scheme M, the paper also gives a
**conditional 149-state numerical bound under Con(NF+CS)**. Under Con(M)
alone, the bound remains **180**. The [conditional proof](NF_EFA_numerical_bounds.md#71-finite-mahlo-scheme-conditional-149-under-connfcs)
includes the elementary resource bound for the existing lower refutation translation.

## Machine releases and replay records

- [Pure NF, 130 states](../nf-bb130) — [original finite replay](Pure_NF_130_EFA_replay.json).
- [NF + AxCount, 141 states](../nf-axcount-bb141) — [original finite replay](NF_AxCount_141_EFA_replay.json).
- [NF + CS, 149 states](../nf-cs-bb149) — [original finite replay](NFCS149_EFA_replay.json).

The three original finite replay records are retained. The paper has been
updated to identify the new formal results and their exact encoding. Original
machine and interpretation credits remain in the linked releases; the NF
paper is by **R. Gutin and E. Glazer**.
