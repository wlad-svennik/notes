# EFA numerical independence bounds for the NF family

R. Gutin — 14 December 2026. Research draft, with AI assistance.

| Target theory | Prior EFA-based bound | Proposed paper transfer |
|---|---:|---:|
| Pure NF | 132 | 130 |
| NF + full AxCount | 169 | 141 |
| NF + full CS | 180 | 149 |

[Complete paper-level transfer argument](NF_EFA_numerical_bounds.md).

The draft targets `EFA + Con(T) ⊢ ∀b ¬Prov_T(⌜BB(k) ≤ numeral(b)⌝)`. The new transfer arguments have not been kernel-certified; in particular the extension arguments and uniform proof translations require independent review. The finite replay records below support the machine-side checks, not the new arithmetized independence theorems. No improved own-consistency bound for the entire finite Mahlo scheme is claimed.

## Machine releases and finite replay records

- [Pure NF, 130 states](../nf-bb130) — [replay](Pure_NF_130_EFA_replay.json).
- [NF + AxCount, 141 states](../nf-axcount-bb141) — [replay](NF_AxCount_141_EFA_replay.json).
- [NF + CS, 149 states](../nf-cs-bb149) — [replay](NFCS149_EFA_replay.json).

All four original files from the research packet are included individually and unchanged. See the proof draft for mathematical dependencies and prior contributions.
