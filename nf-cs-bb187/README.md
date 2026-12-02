# NF + full Cantorian Sets: 187 states

**R. Gutin and E. Glazer — published 2 December 2026**

This release contains the complete **187-working-state, two-symbol, blank-tape machine** for the NF + full Cantorian Sets inconsistency search. The separate halt label is excluded. It reduces the preceding published implementation from 197 to 187 working states.

## Machine and verification

- [Literal transition table](NF_CS_187.tm).
- [Complete portable verification package](NF_CS_187_Verification.zip), including all sources, proof notes, exact construction inputs, original certificates, and publication replay evidence.
- [Unbounded simulation argument](Proof_of_Simulation.txt).
- [Publication replay receipt](PUBLICATION_VERIFICATION.json).
- [SHA-256 checksums](SHA256SUMS).

The table starts in state `0` on a two-way infinite all-zero tape. Its working labels are `0` through `186`, its halt label is `187`, and it has 374 transition rows. Each row records `current_state read_symbol write_symbol direction next_state`. All working labels are reachable in the transition graph.

Exact table SHA-256:

```text
682ffbda65739912d1e3c004e8badf4175d68c4f29f17fe815eefc77fe598d5e
```

The independently checked blank run reaches the exact original standard source seed in **459,665 Turing steps**, with the complete tape support and blank exteriors checked. The state count includes that initialization.

## Replay

Unzip `NF_CS_187_Verification.zip`, then run the following with Python 3.10 or later:

```sh
cd nf-cs-bb187
python3 verify.py
```

The portable verification uses only the Python standard library. The archive's README documents all inputs and the scope of each check; its relative source links are intended to be used after extraction.

## Proof scope

All eight portable verification stages passed. The package includes written unbounded physical simulation and full-CS source-transfer arguments. No fresh complete Lean compilation of the NF+CS endpoint is claimed.

The exact source calibration and component proof boundaries are retained. These are the same full logical targets as the previous releases; a smaller arithmetic core without a complete blank initializer is not counted as a smaller machine.

The engine/framework attribution to James Chang and FireflySentinel is preserved in [LICENSE.ZF_ENGINE.txt](LICENSE.ZF_ENGINE.txt).
