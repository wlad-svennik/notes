# NF + Cantorian Sets in 141 working states

R. Gutin · 30 December 2026

**Experimental branch.** The [machine](machine.tm) uses one fewer working state than [the preceding release](../nf-fiber-bb142/). Lean and OpenTuring verify the following criterion for the exact 141-state file on a blank tape.

$$
M_{141}\downarrow \iff \mathrm{NF}+\mathrm{CS}\vdash\bot .
$$

[The combined theorem](proof/FirstOrder141.lean) connects the packed OpenTuring table to the first-order theory. The proof factors through `Gate42.Generated 2`. The [first-order replay](first-order.log) checks both directions with Lean 4.35.0 and `leanchecker`. The only axioms reported for the final theorems are `propext`, `Classical.choice` and `Quot.sound`.

## What saves the state

The old machine unpaired two fields from the cursor for each command. The new one unpairs a single number and keeps a rank in register R. Let the value in R before the command be \(p\).

| Field | Condition | Command |
| --- | --- | --- |
| 0 | Any \(p\) | MAN checks whether C is 2, increments R if C is positive, then pops the stack |
| \(d+1\) | \(p=0\) | MODE tests the argument \(d\) |
| \(d+1\) | \(p>0\) | AX emits the proof rows for argument \(d\), beginning at rank \(p-1\) |

For example, starting with R zero, two zero fields with positive cache values other than 2 leave R equal to 2. If the stack stays live, the next field 6 requests AX with argument 5 and rank 1. MODE and AX consume the accumulated rank.

The final saving came from the reset. On an empty stack, the increment of T now returns through address 16. From there the controller tests C and hands off to address 20. On a nonempty stack it restores S through address 0. These paths free the zero transition of old state 125 for startup. Old state 124 disappears. [prepare.py](prepare.py) gives the fourteen edits before relabelling.

The [rank argument](proof/RankEpoch.lean) proves that the search reaches encodings of the required scripts even though R survives a reset. [RankTransfer](proof/RankTransfer.lean) handles a second difficulty. The first rank-zero F instance goes directly into the cache. The proof recovers its effect with positive-rank instances and X.

## Verification

| Lean theorem | What it checks |
| --- | --- |
| [`Fiber.early141`](proof/Early141.lean) | Exact file round trip, state count, valid rows, one halt edge, graph accessibility and the equivalence with code 2 |
| [`Wall.physical141`](proof/Enter141.lean) | Blank startup and transfer to the register program, given closure of its controller table |
| [`CountingMachine141.literal_program`](proof/Numerical141.lean) | Controller closure, both simulation directions and script coverage |
| [`CS141.verified`](proof/Bridge141.lean) | OpenTuring's exact table, startup and agreement with the other semantics at every run length |
| [`CS141.stops_iff_generated`](proof/Check141.lean) | OpenTuring halts if and only if the calculus generates code 2 |
| [`CS141.file141`](proof/FirstOrder141.lean) | Exact OpenTuring table, halting iff first-order NF+CS proves a contradiction, and nonhalting iff NF+CS is consistent |

The only halting row is `44 0 0 L 141`. Accessibility refers to the transition graph. The proof leaves the actual outcome of the blank run open.

After **17,548 steps** the machine is in state 127 with the head at −10. The register order is O, T, R, B, C, L, S, W. Their values are 0, 8, 3, 1, 0, 0, 10, 0. There are 33 padding marks. Of the 2,051 register program slots, 14 are unused copies of slot 1974. Keeping the old numbering lets the proofs for unchanged routines carry over.

## Reproduction

Use a checkout containing the sibling `nf-fiber-bb142` directory, Python 3.11 or newer, GNU coreutils, and Lean 4.35.0 with `leanchecker`. Run from this directory. Each output directory must be new.

```sh
sha256sum -c SHA256SUMS
python3 -B reproduce.py --jobs 4 --out build
```

This reconstructs the binary table, regenerates the controller, checks the Lean and OpenTuring proofs, and runs kernel replay on the principal modules. Add `--clean` for an independent source build. [The replay log](replay.log) records the checks. The four OpenTuring modules and [MIT license](OpenTuring/LICENSE) are from [James Chang's OpenTuring](https://github.com/jamesyc/OpenTuring/tree/a7c69d95ed063587a2d5d934a70c5a40b7faa0a6). The renderer and replay follow the [134-state NF+AxCount adapter](../nf-axcount-bb134/replay/openturing134).

The full first-order target uses the support archive, pinned dependencies and model constructions of the preceding release. Its first build can take hours. Subsequent runs use the same [incremental cache](#reusing-the-lean-build) as the machine check. Use `--unpack-only` to inspect the generated sources or `--prepared` with the dependencies already on `LEAN_PATH`.

```sh
python3 -B full.py --jobs 2 --out full-build
```

## Reusing the Lean build

The [restore test](restore.log) used 662 distinct compiled modules across all three releases, plus their pinned dependencies. Each new output directory required zero compilations.

| Theory | Working states | Modules restored | Time including kernel replay |
| --- | ---: | ---: | ---: |
| NF | 129 | 282 of 282 | 48 s |
| NF+AxCount | 134 | 358 of 358 | 35 s |
| NF+CS | 141 | 444 of 444 | 119 s |

These timings exclude one-time cache extraction and the two sibling source unpacking steps. They describe one run on Linux x86-64. The module counts overlap.

The two scripts save each successfully compiled module as soon as it finishes. On the next run choose a fresh output directory. A build interrupted halfway through can reuse the completed work. Set `NF_LEAN_CACHE` to change the shared cache directory. The default is `$XDG_CACHE_HOME/nf-lean`, normally `~/.cache/nf-lean`. Keep the cache outside the source and output trees.

Each key covers the exact Lean version and platform, the module name, source, compiler flags, literal files such as `machine.tm`, and the keys of the modules it imports. For external imports the key also covers the pinned package manifests, import order and checksums of the compiled dependencies. Both scripts check file digests and run `leanchecker` on the endpoints even on a cache hit. The cache stores private and server objects, intermediate representation files and build logs alongside the main Lean objects.

Only restore an archive from a trusted build. A checksum can detect damage but cannot certify a third-party binary. To use the private Linux x86-64 checkpoint with Lean 4.35.0, run the following commands from the release directory. Choose an empty restore directory. The cache contains the precompiled Mathlib dependencies and works offline.

```sh
mkdir -p ../restored
tar --zstd -xf /path/to/NFLean435-Cache.tar.zst -C ../restored
bash ../restored/nf-lean/restore.sh
export NF_LEAN_CACHE="$(cd ../restored/nf-lean && pwd)"
python3 -B full.py --jobs 2 --out restored-build
```

For a source-only audit use `--clean` with either command. The full clean build uses Lake's standard pinned dependency download. To test file and flag changes, rollback, and detection of damaged objects, run `python3 -B test_cache.py`.

### NF and NF+AxCount

Run these commands from this release directory to use the cache with the two sibling releases. Choose a fresh directory for each run. Use `Numerical` instead of `EndToEnd` for a check of the machine without the model theory.

```sh
for release in nf-bb129 nf-axcount-bb134
do
  python3 -B "../$release/reproduce.py" --unpack-only --out "$release-build"
  python3 -B lean_cache.py "$release-build/NF_CS_Full_Lean" EndToEnd --jobs 2
done
```

The machine construction is by R. Gutin. The companion work on NF and NFU is by R. Gutin and E. Glazer. AI assistance was used for construction and verification.
