# OpenTuring proofs for ten binary machines

The three NF tables still use **130, 136 and 143 working states**. The tables in `revised/` shorten computations by changing one row. All ten equivalences are proved for unbounded runs from the blank tape. The scanner search in [Scanner](Scanner/README.md) addresses the separate question of removing a state.

## Results

The two times in each row reach exactly the same live configuration. The time difference is also a guaranteed lower bound on the saving **if that machine ever halts**. No assumption of termination is needed for the checkpoint computations.

| Source | Machine | Working states | Original steps | Revised steps | Saved |
|---|---|---:|---:|---:|---:|
| R. Gutin | Pure NF | 130 | 432,108 | 387,810 | 44,298 |
| R. Gutin | NF + AxCount | 136 | 430,128 | 385,830 | 44,298 |
| R. Gutin | NF + CS | 143 | 431,118 | 386,820 | 44,298 |
| R. Gutin | PA | 140 | 432,506 | 387,598 | 44,908 |
| R. Gutin | Z₂ | 141 | 438,470 | 393,562 | 44,908 |
| R. Gutin | Z | 150 | 433,500 | 388,592 | 44,908 |
| R. Gutin | ZF | 145 | 436,482 | 391,574 | 44,908 |
| Lokesh-0110 | Z₂ | 139 | 432,506 | 387,598 | 44,908 |
| Lokesh-0110 | Z | 147 | 12,379 | 11,849 | 530 |
| Lokesh-0110 | ZF | 143 | 436,482 | 391,574 | 44,908 |

The NF checkpoint has state 127, address 598, 443 padding ones and the seven registers [0, 0, 9, 0, 30, 0, 49]. Six other pairs use state 127, address 342, 444 padding ones and [0, 0, 9, 0, 31, 0, 49]. Z147 uses its own earlier checkpoint in state 25. See [results.csv](results.csv) for the numerical tape contents. The absolute head positions and shortcut counts in that CSV are independent Python measurements. Lean's packed representation records the state and both tape rays relative to the head.

## The contraction

The only way to enter state 5 from a different state writes zero and moves right. When state 5 scans a one, the original run therefore takes the following three steps, shown as rows in the order state, read, write, move, destination.

```text
5  1 1 L 5
5  0 0 R 32
32 1 1 L 2
```

The first two steps restore the same head and tape in state 32. The revision replaces only the first row by `5 1 1 L 2`. Every revised step simulates one or three old steps. Each matched segment has positive length and every matched endpoint agrees exactly. The invariant applies to the revised machine at matched endpoints. The intermediate visit to state 5 inside an old segment need not obey it.

## Proof map

All new declarations live under `TenMachines`. The following claims are machine-level theorems.

- [Shortcut.lean](TenMachines/Shortcut.lean) proves a generic OpenTuring `SegmentSimulation` and applies its two-way halting theorem.
- [Timing.lean](TenMachines/Timing.lean) proves the exact prefix relation. Every revised run of length n from a valid configuration has an original run of length n + 2k to the same configuration, with k at most n. The theorem `terminal_iff` preserves every predicate on the final state and tape.
- [Files.lean](TenMachines/Files.lean) and [Proofs](TenMachines/Proofs) check each literal against the corresponding included table text, every row destination, canonical packing, and the unique halt row. Working states run from 0 through N−1. The row for state 44 reading zero writes zero, moves left and enters the external terminal label N.
- [Bridge.lean](TenMachines/Bridge.lean) and [Classic](TenMachines/Classic) transport the claims to `NFCS.Binary.Halts`, where the terminal configuration is absorbing. The final write and motion are retained. Both tables have paths to every label in the transition graph. Such graph paths need not be realized from a blank tape.
- [All.lean](TenMachines/All.lean) combines the ten results as `all_equivalent` and `same_outputs`. These theorems do not rely on finite replay.
- [Runs](TenMachines/Runs) contains twenty exact startup replays with OpenTuring's `replay_segment` tactic. [Saving.lean](TenMachines/Saving.lean), [NF.lean](TenMachines/NF.lean) and [Other.lean](TenMachines/Other.lean) combine them with the simulation. For example, `TenMachines.NF130.saving` gives, for every original halt after m steps in y, a revised halt after n steps in y with m = n + 44,298 + 2k and 0 ≤ k ≤ n − 387,810.
- [Scanner.lean](TenMachines/Scanner.lean) proves 56 finite scanner runs. The search for other potential scanners is implemented in C++.

The proofs preserve whatever theory calibration is established for each original machine. The upstream derivability, consistency and model-theoretic arguments are outside this build. For example, to transfer a theorem of the form `NFCS.Binary.Halts originalTable ⟨0,0,0⟩ ↔ P` after matching the original declaration, compose it with `classic_iff.trans`. Nothing here decides consistency or proves global state minimality.

## Reproduction

Use Lean and Lake 4.36.0, Python 3.11 or newer with assertions enabled, Bash and GNU coreutils. The optional state searches require a C++17 compiler with 128-bit integers such as GCC. The matching OpenTuring source subset is included. No Mathlib checkout or network access is needed once Lean is installed.

```bash
bash verify.sh python
bash verify.sh core
bash verify.sh nf
bash verify.sh all
bash verify.sh search
```

Each command can be run independently. The Python check validates the source blob IDs, regenerates the revised files and Lean inputs in a temporary directory, and reruns the three finite controller checks. The core build verifies all ten unbounded equivalences and the scanner witnesses. The NF build includes the six NF startup runs. The full build includes all 7,428,486 startup transitions, the declaration audit and a separate Lean kernel recheck of selected modules. The full build can take considerable time. Adjust `LEAN_NUM_THREADS` to suit local memory. The search command runs the two C++ enumerations separately from Lean.

The printed axiom audit rejects any unexpected axiom, including proof placeholders and compiler trust. The separate `leanchecker` pass covers the shared lemmas and selected aggregate modules. It does not re-elaborate all the input modules. The build logs and the declaration audit are in [logs](logs).

## Provenance

The ten original files and their pinned blob IDs are listed in [SOURCES.tsv](SOURCES.tsv). They come from [R. Gutin's notes](https://github.com/wlad-svennik/notes/tree/6a62fe28c78bd6be2d929f842409b42dccfc2e1a) and [Lokesh-0110's records](https://github.com/Lokesh-0110/busy-beaver-records/tree/b011737359dd73ba47c4e970b1061756102a0c3a). The NF paper is by R. Gutin and E. Glazer.

The six included [OpenTuring](https://github.com/jamesyc/OpenTuring/tree/a7c69d95ed063587a2d5d934a70c5a40b7faa0a6) modules are unmodified, with James Chang's MIT license in [OpenTuring/LICENSE](OpenTuring/LICENSE). The NF130 input is byte-identical to [OpenTuring's NF130 table](https://github.com/jamesyc/OpenTuring/blob/a7c69d95ed063587a2d5d934a70c5a40b7faa0a6/NF130/data/nf130.tm). The 143-state NF + CS machine here is distinct from OpenTuring's NFCS149 example.

[BinaryTM.lean](TenMachines/BinaryTM.lean) uses the binary semantics from the Z147 proof template in `z-bb147/z-147-full.zip`, with a Lean module header. The serializer adapts the NF + AxCount proof's `Serialize.lean` to OpenTuring's packing. [walk.py](Scanner/walk.py) and the three arithmetic programs come from the NF machine packages. Input rows use the same text convention throughout. OpenTuring stores the direction in the low bit and the write bit immediately above it.
