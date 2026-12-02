# Full NF: 163 states

**R. Gutin and E. Glazer — 2 December 2026**

This release contains a complete **163-working-state, two-symbol, blank-tape
machine**, improving the project's preceding complete [164-state machine](../nf-bb164/).
The count includes initialization and excludes the separate halt label.

The construction preserves the inherited **full, pure NF inconsistency search,
including extensionality**. The new source refinements, physical simulation and
initialization are verified relative to that existing logical calibration.

## Files

- [Literal transition table](NF_163.tm).
- [Self-contained verification packet](NF_163_Verification.zip), with the source
  refinement chain, independent checkers, mathematical proof notes, original
  certificates and pinned engine materials.
- [Reduction report](Reduction_Report.txt), including the structural argument,
  subsequent experiments and their limits.
- [Mathematical simulation proof](Proof_of_Simulation.txt).
- [Fresh publication replay](PUBLICATION_VERIFICATION.json).
- [SHA-256 checksums](SHA256SUMS).

The table, verification ZIP and report retain the exact bytes of the dated
research deliverables. `PUBLICATION_VERIFICATION.json` records their original
filenames, shorter public filenames and hashes.

## Machine conventions

| Property | Value |
| --- | --- |
| Working states | `0` through `162` |
| Initial state | `0` |
| Halt label | `163` |
| Tape symbols | `0`, `1` |
| Blank symbol | `0` |
| Tape | Two-way infinite |
| Initial head position | `0` |
| Transition rows | 326 |

Each row is `current_state read_symbol write_symbol direction next_state`,
where the direction is `L` or `R`. Begin on the entirely blank tape.

Exact table SHA-256:

```text
c7c69772bb5020f43c15e2e448aa496f89b481a7b2c3c5a9ba3d82965116dc5e
```

Independent blank-tape execution reaches the exact standard source seed after
**32,145 Turing steps**: source PC 0, `ENUM = 1`, and the other eight registers
zero. The complete tape support and blank exteriors are checked. The resulting
canonical frame contains 106 one-cells, with head position -7 and source-root
state 152.

## Reproduce the verification

Extract `NF_163_Verification.zip` and run:

```sh
python3 NF_163_Verification/verify.py
```

Use Python 3.10 or later. The verifier uses only the standard library and needs
no network access, native search executable or previous workspace. It checks
the input manifest before and after replay and writes
`NF_163_Verification/verification-output/RESULT.json`.

The complete final machine passes **5,259 full source-interface checks**:
2,279 entries, 2,978 ordinary arithmetic outcomes, and two additional outcomes
from the actual tape word issued by the direct decrement continuation.
It also satisfies all **56 transition-row hypotheses** of the unbounded unary
engine. The written induction and local tape identities supply the argument
for arbitrary natural register values and padding.

The packet includes independently checked source refinements, exact controller
and initialization certificates, arbitrary-tail engine identities, the
simulation-overhead bound and a separate review of the proof composition.

## Structural reduction

The relevant comparison block receives `TOP = a`, `CACHE = c`, `PARAM = p`
and `LEFT = 0`. Its complete observable effect is:

- Return `TOP = p` when `a = c`, and `TOP = 0` otherwise.
- Finish with `LEFT = CACHE = PARAM = 0`.
- Leave the other five registers unchanged.

The old routine constructed an absolute difference and restored a payload
register immediately before clearing it. A destructive comparison implements
the required effect in eleven source instructions rather than fifteen.
The surrounding register-location refinement and duplicate-increment quotient
are also proved; the complete logical source decreases from 2,285 to 2,279
instructions.

At one loop continuation, the machine directly issues the next TOP decrement.
Both positive and zero returns are checked from its actual issued tape word.
This permits an arithmetic gate to share a physical state with a controller
continuation. The prepared computation core has 162 states; a shared helper
and startup construction yields the complete 163-state machine.

If the new logical source halts within `k` primitive instructions, including
HALT, the physical machine halts within `32145 + 4*k*k + 328*k` steps. This is
a conditional simulation-overhead bound.

## Proof scope and attribution

The admission is relative to the inherited full-NF logical calibration.
Correctness combines ordinary mathematical induction and refinement arguments
with executable certificates. This release does not claim a fresh end-to-end
Lean/PRA build, a new PA-internal independence proof or global state minimality.
The subsequent bounded searches found no complete 162-state machine; their
limits do not establish its impossibility.

NF research credits: **R. Gutin and E. Glazer**.

The pinned ZF191 unary-engine and proof materials originate from
`FireflySentinel/busy-beaver-llm-experiment`, commit
`13e4190f8a56988f248bc95ecd2fc4a3958e7996`.
The [MIT engine license](LICENSE.ZF_ENGINE.txt), also inside the verification
packet, credits James Chang and FireflySentinel.
