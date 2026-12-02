# Full NF: 164 states

**R. Gutin and E. Glazer — published 2 December 2026**

This release contains the complete **164-working-state, two-symbol, blank-tape machine** for the Full NF inconsistency search. The separate halt label is excluded. It reduces the preceding published implementation from 173 to 164 working states.

## Machine and verification

- [Literal transition table](NF_164.tm).
- [Complete portable verification package](NF_164_Verification.zip), including all sources, proof notes, exact construction inputs, original certificates, and publication replay evidence.
- [Unbounded simulation argument](Proof_of_Simulation.txt).
- [Publication replay receipt](PUBLICATION_VERIFICATION.json).
- [SHA-256 checksums](SHA256SUMS).

The table starts in state `0` on a two-way infinite all-zero tape. Its working labels are `0` through `163`, its halt label is `164`, and it has 328 transition rows. Each row records `current_state read_symbol write_symbol direction next_state`. All working labels are reachable in the transition graph.

Exact table SHA-256:

```text
ece8fb36a118bfde12cb1bbad6747f2ad89aa2dafd6c53a5800d2926100682ed
```

The independently checked blank run reaches the exact original standard source seed in **38,793 Turing steps**, with the complete tape support and blank exteriors checked. The state count includes that initialization.

## Replay

Unzip `NF_164_Verification.zip`, then run the following with Python 3.10 or later:

```sh
cd nf-bb164/verification/NF164_Verification
python3 verify.py
```

The portable verification uses only the Python standard library. The archive's README documents all inputs and the scope of each check; its relative source links are intended to be used after extraction.

## Proof scope

The eleven executable checks, the written unbounded simulation, and the inherited full-NF logical calibration are distinguished in the included documentation. No fresh end-to-end Lean compilation of NF164 is claimed.

The exact source calibration and component proof boundaries are retained. These are the same full logical targets as the previous releases; a smaller arithmetic core without a complete blank initializer is not counted as a smaller machine.

The engine/framework attribution to James Chang and FireflySentinel is preserved in [LICENSE.ZF_ENGINE.txt](LICENSE.ZF_ENGINE.txt).
