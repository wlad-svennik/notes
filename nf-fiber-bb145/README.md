# NF + Cantorian Sets in 145 working states

R. Gutin · 18 December 2026

[This binary machine](machine.tm) halts from the blank tape if and only if NF with the full Axiom of Cantorian Sets proves a contradiction. Lean 4.35.0 verifies both implications in [Verified145.lean](proof/Verified145.lean).

The [combined theorem](proof/FiniteMahlo145.lean), `Fiber.verified145`, also gives the finite-Mahlo criterion. Halting is equivalent to a refutation of ZFC plus the existence of an $n$-Mahlo cardinal for **some** natural number $n$. Nonhalting is equivalent to consistency at **every** finite level. These are conditional equivalences. The actual outcome of the run remains open.

## Where the state went

| Quantity | [Previous machine](https://github.com/wlad-svennik/notes/tree/main/nf-fiber-bb146) | This machine |
| --- | ---: | ---: |
| Postfix symbols | 144 | 139 |
| Register instructions | 2,070 | 1,985 |
| Working states outside the decoder | 93 | 93 |
| Decoder states | 53 | 52 |
| Working states | 146 | 145 |

The [first six rules](word.txt) stay fixed. The last rule replaces the test $s(H(s(zJ)))$ by $s(H z)$ and gives the sample and reader independent names. The [proof note](Proof.md) explains why the simpler rule suffices.

The [layout](layout.json) contains the binary parse and decoder transitions. [Reconstruction](reconstruct.py) uses the [146-state table](reference146.tm) as a template and compares the result byte for byte. The Lean proof independently checks the final table, including the order and spacing of all 290 rows. No claim of minimality is made.

## Verification

The alphabet is binary. Start in state 0 at cell 0 of a two-way infinite all-zero tape. Labels 0 through 144 are working states. Label 145 is the halt label. State 44 reading 0 gives the only transition to halt. Each line lists state, scanned bit, written bit, motion and successor.

The [numerical replay](numerical-replay.log) built the 120-module numerical proof from source and checked the word and serialization. The [full verification log](replay.log) records the remaining checks. The 484-module closure used 121 freshly built numerical and serialization modules, 21 further modules built for this release, and 342 unchanged modules from the checked 146-state build. The endpoint depends only on `propext`, `Classical.choice` and `Quot.sound`. Files with older state counts in their names supply reusable lemmas.

To replay from source, use Python 3.11 or newer, Lean 4.35.0, leanchecker and Lake. Use a new output directory for each build.

```sh
sha256sum -c SHA256SUMS
python3 -B reconstruct.py
python3 -B reproduce.py --jobs 2 --out build-full
```

With the pinned Mathlib dependencies on `LEAN_PATH`, add `--prepared`. To run just the numerical proof, word and file checks without Mathlib, use the following command.

```sh
python3 -B reproduce.py --target Numerical --jobs 2 --out build-numerical
```

The machine and reduction are by R. Gutin. The companion NF paper is by R. Gutin and E. Glazer. The construction and verification used AI assistance.
