# Full NF: complete 161-state machine

**R. Gutin — 2 December 2026**

This release contains a complete **161-working-state, two-symbol Turing
machine**, started on an entirely blank, two-way infinite tape. The count
includes initialization and excludes the separate halt label. It improves the
preceding complete 162-state implementation by one state, and the 163-state
implementation at the beginning of this research session by two states.

The logical source is unchanged. It implements the inherited full NF
inconsistency search, including extensionality. The reduction changes the
physical controller and its representation of continuations.

## What saves the state

At source instruction 2234, the program clears `TOP`. Every visit to that
instruction has `PARAM = 0`. There are exactly two incoming source edges:

| Incoming edge | Why `PARAM` is zero |
| --- | --- |
| The zero outcome of instruction 2232, `CD PARAM` | The preceding test has established zero. |
| The positive self-edge of instruction 2234, `CD TOP` | Decrementing `TOP` preserves `PARAM`. |

The initial source PC is 0, so induction proves this property for every
natural initial register tuple at PC 0. The physical controller can therefore
perform an extra decrement of `PARAM` during this continuation. The zero
decrement terminates and leaves every logical register unchanged. It supplies
a useful return path and allows two control states to share a continuation.

The result is a 160-state running core. A counted startup state, also used
during normal operation, gives the complete 161-state machine. The final table
is checked with that helper present. No source instruction or decrement
outcome is removed.

## Reproduce the verification

Download and extract `NF_161_Verification.zip`, then run with Python 3.10 or
later:

```sh
python3 NF_161_Verification/verify.py --out nf161-result.json
```

The verifier uses only the standard library. It needs no network connection,
native search executable, previous workspace, or separately installed proof
assistant. It checks the input manifest, replays the new finite certificates,
and extracts and rechecks the included NF163 packet in a temporary directory.
The final status is `PASS_PORTABLE_COMPLETE161_VERIFICATION`.

The finite checks establish the hypotheses of the all-natural simulation
argument in [PROOF.md](PROOF.md). The proof uses the inherited universal unary
engine and the two-edge zero lemma above; it does not extrapolate from sampled
register values.

## Machine and certificate

| Property | Value |
| --- | --- |
| Working states | 161, labelled `0` through `160` |
| Initial state | `0` |
| Halt label | `161` |
| Initial head position | `0` |
| Tape symbols and blank | `0`, `1`; blank `0` |
| Tape | Two-way infinite |
| Transition rows | 322 |
| Logical source leaves | 2,279 |
| Arithmetic instructions | 2,050 |
| Arithmetic return outcomes | 2,978 |
| Verified source-interface phases | 2,979 |
| Finite literal controller segments | 2,980 |
| Additional proved-zero engine calls in the phase certificate | 1 |
| Universal unary-engine row hypotheses | 56 |
| Blank-tape transitions to the admitted frame | 434,905 |
| Standard source prefix to the same logical seed | 383 |

Each line of [NF_161.tm](NF_161.tm) has the form
`current_state read_symbol write_symbol direction next_state`, with direction
`L` or `R`. Exact table SHA-256:

```text
daff75c16a3aef6badcfe85c4c4b6aca7c65787181af9d046385c875c13bacbc
```

After the checked blank prefix, the machine represents source PC 0 with
registers `[0,6,0,0,0,0,0,0,2]`, in logical order
`CARRY, ENUM, STACK, LEFT, CACHE, TOP, PARAM, OUT, STREAM`. The standard source
execution reaches exactly this PC and vector after 383 literal source steps
without halting. Determinism therefore connects the initializer to the
standard NF search without a new seed-class assumption. The complete endpoint
tape is checked, including both blank exteriors.

## Contents of the verification archive

- `NF_161.tm`: the complete literal table.
- `machine.json`: conventions, physical state correspondence, frame dimensions,
  and exact expected endpoints.
- `source.sites.json`: the unchanged logical source.
- `issued_word_map.json`: all 2,050 physical continuation words.
- `verify.py`: portable replay of the new and inherited checks.
- `PROOF.md`: the source invariant, simulation, progress, initialization, and
  proof scope.
- `certificates/`: the frozen phase list, zero-fact certificate, exceptional
  continuation, independent checks, and exact source-prefix trace.
- `inherited/NF_163_Verification.zip`: the byte-identical predecessor packet,
  including the source-refinement chain and pinned unary-engine materials.
- `MANIFEST.json`: SHA-256 bindings for the packet's inputs.

The 2,980 finite segments contain 435,760 literal controller steps. The single
extra zero-engine call has a universally finite duration that depends on
register lengths and padding. Adding one abstract macro event gives 435,761
certificate events; **that number is not a literal machine runtime bound**.

## Scope and attribution

The claim is a complete counted implementation, verified by exact finite
certificates and ordinary mathematical simulation arguments, relative to the
inherited full-NF logical calibration. This release does not claim a fresh
end-to-end Lean/PRA build, a new PA-internal independence theorem, or that 161
is minimal. Earlier quantitative runtime-overhead formulas are not asserted
for this table.

This machine and reduction are credited to **R. Gutin**. References to the NF
paper retain its authorship: **R. Gutin and E. Glazer**. Historical verification
archives retain their original bytes.

The unary-engine materials are pinned to
`FireflySentinel/busy-beaver-llm-experiment`, commit
`13e4190f8a56988f248bc95ecd2fc4a3958e7996`. The unchanged
[MIT engine license](LICENSE.ZF_ENGINE.txt) retains the upstream copyright
notices for James Chang and FireflySentinel.
