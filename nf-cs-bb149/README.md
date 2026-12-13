# NF + Cantorian Sets: 149-state blank-tape machine

R. Gutin — 13 December 2026

The machine in [NFCS149.tm](NFCS149.tm) has 149 working states, two symbols, and 298 transition entries. It starts in state 0 at cell 0 on an all-zero, two-way infinite tape. Each line gives the source state, scanned bit, written bit, direction and target. States 0–148 work; target 149 halts. The sole halt transition is `44 0 0 L 149`.

The original verification package reports that the machine halts on the all-zero tape if and only if first-order NF plus full Cantorian Sets (every Cantorian set is strongly Cantorian) derives falsum. It also reports the analogous equivalence for ZFC plus the finite Mahlo scheme. The source package records `CompactCS.blank_halts_iff_nfcs_refutes` in `proof/FullH.lean` and `NFCS.checked_machine` in `proof/EndToEnd.lean`. See the original endpoint log reproduced in [endpoint.txt](endpoint.txt). The full Lean build has not been rerun during this publication.

## Verification archive

The original `NFCS149.zip` (6,286,679 bytes; 137 local Lean source modules, upstream sources, logs and reconstruction scripts) is separate from this commit. Its SHA-256 is `af76efb9379f3f2d438ef0fac22a69b40b21d29c7063829637217b17ee445e0a`. The standalone machine matches the table inside the archive byte-for-byte. The archive itself is not included in this commit.

Check the published table with `sha256sum -c SHA256SUMS`.

## Provenance

The construction builds on the 132-state NF design in [Glazer's repository](https://github.com/elliotglazer/busy-beaver/tree/0a48d27d6ff5535919a567d3fdd8f3d33e9c9f1b/research-notes/nf132-20261210), credited there to GPT-6.3-Astra, and earlier NF+CS work. R. Gutin supplied the earlier machine architecture. The NF paper is by R. Gutin and E. Glazer. The new construction, code and verification used AI assistance. No independent human review or minimality claim is made.
