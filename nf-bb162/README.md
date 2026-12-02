# Full NF: 162 states

**R. Gutin — 2 December 2026**

This release contains a complete **162-working-state, two-symbol, blank-tape
machine**, improving the preceding complete [163-state machine](../nf-bb163/).
The count includes initialization and excludes the separate halt label.

The construction preserves the inherited **full NF inconsistency search,
including extensionality**. Its logical source is byte-for-byte unchanged from
NF163. The new reduction changes the controller's representation of arithmetic
continuations and supplies a counted blank-tape initializer.

## Files

- [Literal transition table](NF_162.tm).
- [Self-contained verification packet](NF_162_Verification.zip), containing the
  source, explicit continuation-word map, finite certificates, portable verifier,
  mathematical proof, and the complete preceding verification packet.
- [Simulation proof](PROOF.md).
- [Verification result](VERIFICATION_RESULT.json).
- [Fresh publication replay](PUBLICATION_VERIFICATION.json).
- [SHA-256 checksums](SHA256SUMS).

## Machine conventions

| Property | Value |
| --- | --- |
| Working states | `0` through `161` |
| Initial state | `0` |
| Halt label | `162` |
| Tape symbols | `0`, `1` |
| Blank symbol | `0` |
| Tape | Two-way infinite |
| Initial head position | `0` |
| Transition rows | 324 |

Each row is `current_state read_symbol write_symbol direction next_state`,
where the direction is `L` or `R`. Begin on the entirely blank tape.

Exact table SHA-256:

```text
f0fba7dcb6dddfb28c1d7094b82625ad240178c0afbbdc417651a6fe4469f678
```

After **436,253 Turing steps**, independent literal execution reaches a canonical
source-PC-0 frame with logical registers `[0,6,0,0,0,0,0,0,2]`, ordered as
`CARRY, ENUM, STACK, LEFT, CACHE, TOP, PARAM, OUT, STREAM`.
The entire tape support is checked: nine register blocks, no extra blocks or
spectator bits, and both exteriors blank.

The accepted standard source execution, starting at PC 0 with
`[0,1,0,0,0,0,0,0,0]`, reaches exactly that PC and register vector after **383
literal source steps**, without halting. Determinism supplies the connection
to the standard source execution. A broader seed-class theorem is unnecessary.

## Reproduce the verification

Extract `NF_162_Verification.zip` and run:

```sh
python3 NF_162_Verification/verify.py --out nf162-result.json
```

Use Python 3.10 or later. The verifier uses only the standard library, needs
no network connection, and checks its input manifest before and after replay.
It also extracts the included NF163 packet into a temporary directory and
replays that packet's source refinements and unary-engine checks. The complete
final status is `PASS_PORTABLE_COMPLETE162_VERIFICATION`.

The final table passes **2,979 finite controller phases**: one canonical entry
at source PC 0 and every one of the **2,978 arithmetic return outcomes**.
An explicit 51-cell word is assigned to each of the **2,050 arithmetic source
instructions**. The table satisfies all **56 transition-row hypotheses** of the
unbounded unary engine. The written induction quantifies over arbitrary natural
register values and padding; bounded register samples are not its justification.

## The state-saving idea

The former sufficient condition required a canonical physical entry for every
logical instruction. The new simulation starts at canonical PC 0, then follows
the actual continuation word produced by each arithmetic operation. Each
positive and zero return is checked against the exact word assigned to its
next source instruction.

Two controller rows first change the continuation encoding. Redirecting the
sole incoming arm to one decoder state then removes that state. The resulting
warm computation core has 161 states; a startup state shared with a warm helper
gives the complete 162-state machine. The complete-table certificates include
that helper behavior.

The deliberately stronger all-canonical-entry diagnostic fails at exactly one
artificial entry, source PC 7. That instruction is still implemented through
its actual carried continuation. No logical instruction or decrement outcome
is omitted from the new certificate.

## Proof scope and attribution

Admission combines exact executable certificates with written all-natural
simulation arguments, relative to the inherited full-NF logical calibration.
This release does not claim a fresh end-to-end Lean/PRA build, a new PA-internal
independence theorem, or global state minimality. The preceding NF163 runtime
overhead formula is not asserted for this new table.

This machine and reduction are credited to **R. Gutin**. The **NF paper is by
R. Gutin and E. Glazer**. Historical archives retain their original bytes.

The pinned ZF191 unary-engine materials originate from
`FireflySentinel/busy-beaver-llm-experiment`, commit
`13e4190f8a56988f248bc95ecd2fc4a3958e7996`.
The unchanged [MIT engine license](LICENSE.ZF_ENGINE.txt), also included in the
verification packet, retains its upstream copyright notices.
