# NF + full Rosser Axiom of Counting: 173 states

**R. Gutin and E. Glazer — published 2 December 2026**

This release contains the complete **173-working-state, two-symbol, blank-tape machine** for the NF + full Rosser Axiom of Counting inconsistency search. The separate halt label is excluded. It reduces the preceding published implementation from 182 to 173 working states.

## Machine and verification

- [Literal transition table](NF_AxCount_173.tm).
- [Complete portable verification package](NF_AxCount_173_Verification.zip), including all sources, proof notes, exact construction inputs, original certificates, and publication replay evidence.
- [Unbounded simulation argument](Proof_of_Simulation.txt).
- [Publication replay receipt](PUBLICATION_CHECK.json).
- [SHA-256 checksums](SHA256SUMS).

The table starts in state `0` on a two-way infinite all-zero tape. Its working labels are `0` through `172`, its halt label is `173`, and it has 346 transition rows. Each row records `current_state read_symbol write_symbol direction next_state`. All working labels are reachable in the transition graph.

Exact table SHA-256:

```text
9687b7d3c714a1698dd526660fb078896260100fe21abb74ab12eafe61e30c53
```

The independently checked blank run reaches the exact original standard source seed in **38,821 Turing steps**, with the complete tape support and blank exteriors checked. The state count includes that initialization.

## Replay

Unzip `NF_AxCount_173_Verification.zip`, then run the following with Python 3.10 or later:

```sh
cd nf-axcount-bb173
python3 verify.py
python3 kernel/check_receipts.py
```

The portable verification uses only the Python standard library. The archive's README documents all inputs and the scope of each check; its relative source links are intended to be used after extraction.

## Proof scope

The package includes completed Lean component receipts for all 6,014 controller windows, 38 blank-run segments (38,821 steps), and 80 engine lemmas. Global composition and parts of the logical calibration remain written arguments.

The exact source calibration and component proof boundaries are retained. These are the same full logical targets as the previous releases; a smaller arithmetic core without a complete blank initializer is not counted as a smaller machine.

The engine/framework attribution to James Chang and FireflySentinel is preserved in [LICENSE.ZF_ENGINE.txt](LICENSE.ZF_ENGINE.txt).
