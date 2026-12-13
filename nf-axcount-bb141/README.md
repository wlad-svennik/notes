# NF + Rosser's Axiom of Counting in 141 states

R. Gutin — 13 December 2026

The [literal binary machine](NF_AxCount_141.tm) has 141 working states (0–140) and 282 transitions. It starts in state 0 at cell 0 of an all-zero two-way infinite tape. Its sole halt transition is `44 0 0 L 141`.

The original Lean verification package reports that the machine halts on the blank tape if and only if pure NF with full Rosser Counting derives a contradiction. Counting applies to every internal natural number, including nonstandard ones. The combined theorem is `CountingMachine.checked_machine` in `proof/EndToEnd.lean`; `Published.file_matches` identifies the literal table with the certified table. See the [supplied endpoint log](end-to-end.txt).

This improves the 169-state construction of 12 December by 28 states. It extends the 132-state NF construction with two additional equations and a 47-state shared decoder, in place of the original 38-state decoder. The reconstruction count is 132 − 38 + 61 − 14 = 141.

## Files

- [NF_AxCount_141.tm](NF_AxCount_141.tm): exact original transition table.
- NF_AxCount_141.zip: original verification package (6,374,060 bytes), containing 136 local Lean modules, dependency sources, reconstruction scripts, certificates, and verification logs.
- NF_AxCount_141.pdf: standalone proof note.
- [SHA256SUMS](SHA256SUMS): digest of the machine.
- [end-to-end.txt](end-to-end.txt): endpoint log from the supplied archive.

The ZIP and standalone PDF are intended as accompanying uploads. Their original SHA-256 digests are:

| File | SHA-256 |
|---|---|
| NF_AxCount_141.zip | `013eba20d447b727e4569735e6bfedd3a597ad16235234043165c5e05e1139e8` |
| NF_AxCount_141.pdf | `eb591741462708f237e1953cc1458947d94b34566cf795940bf6b27cbddca917` |

All 162 entries in the supplied archive's checksum manifest were checked during publication. The standalone table matches its archived `proof/machine.tm` byte-for-byte. The original archive reports a staged clean replay of the 136 local modules, using previously compiled upstream dependencies; Lean was not rerun during this GitHub publication.

## Replay

Extract the verification archive, enter its NF_AxCount_141 directory, and follow the included README. For Lean 4.35.0:

```sh
python3 reproduce.py --target Numerical --out numeric-build --jobs 2
python3 reproduce.py --target EndToEnd --out full-build --jobs 2
python3 reproduce.py --target RankMachine --out rank-build --jobs 2
```

The first target uses Lean's standard distribution; the latter two require the pinned dependencies. The archive contains an optional rank-scheme comparison. No minimum-state claim or separate EFA-internal numerical Busy Beaver independence bound is asserted here.

## Provenance

The construction builds on [E. Glazer's 132-state NF machine](https://github.com/elliotglazer/busy-beaver/tree/0a48d27d6ff5535919a567d3fdd8f3d33e9c9f1b/research-notes/nf132-20261210), credited there to GPT-6.3-Astra; the [169-state NF+AxCount machine](https://github.com/elliotglazer/busy-beaver/tree/691158c0bd59e13d687fecee531f5d23763fc2f4/research-notes/six-20261212/AxCount169) is the previous comparison. Earlier NF and NF+CS verification infrastructure is reused. The NF paper is by R. Gutin and E. Glazer. Construction, verification and writing used AI assistance.
