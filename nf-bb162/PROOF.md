# Simulation proof for the complete 162-state NF machine

**R. Gutin — 2 December 2026**

## 1. Statement and fixed objects

Let `M` be the complete binary machine in `NF_162.tm`, with working states
`0..161`, initial state `0`, and halt label `162`. It starts at head position
zero on a wholly blank, two-way infinite tape. Its SHA-256 is:

```text
f0fba7dcb6dddfb28c1d7094b82625ad240178c0afbbdc417651a6fe4469f678
```

Let `S` be the source program in `source.sites.json`, with SHA-256:

```text
03c21443f5f8f3be0cd33ff82f00c5aacc20e9d2e2925a2b9a65ebcb2b364ae9
```

The claim proved by the composition below is:

> `M` halts from blank tape if and only if `S` halts from source PC 0 with
> logical registers `[0,1,0,0,0,0,0,0,0]`.

The unchanged inherited logical calibration identifies the latter computation
with the full first-order NF inconsistency search, including extensionality.
The present reduction changes neither that source nor that calibration.
References to the NF paper are to the work of R. Gutin and E. Glazer.

The proof has four parts: a finite source-prefix identity, an exact blank-tape
endpoint, a finite controller certificate, and an all-natural unary-engine
simulation. The last two compose by induction with explicit progress.

## 2. Logical source semantics

The source consists of 2,279 leaves of a full binary tree. Its primitive
arithmetic instructions increment or conditionally decrement one of nine
natural registers. Pure jumps and a halt complete the control flow.

`verify.py` reconstructs the tree intervals from the literal leaf paths. It
computes the control-flow edges directly from the instruction semantics,
independently of the native compiler or reduction search. Contracting pure
jumps produces 2,050 arithmetic vertices and 2,978 arithmetic outcomes. Every
pure-jump chain has a checked rank of at most two; a cycle of pure jumps is
rejected. Every arithmetic vertex is in the abstract outcome graph from PC 0.

Both outcomes of every conditional decrement are retained. The controller
certificate imposes no upper bound or source invariant on register values.

The preceding packet proves the all-natural source refinements leading to
this exact source: a register-location transfer, an arithmetic quotient, and
the destructive-comparison refinement. The new verifier extracts and runs the
byte-identical preceding packet, checks all eight of its replay stages, and
checks that its final source hash is the one above. Its earlier logical
calibration and pinned upstream proof materials remain explicit dependencies.

## 3. Physical register representation and engine

Logical register order is:

```text
CARRY, ENUM, STACK, LEFT, CACHE, TOP, PARAM, OUT, STREAM.
```

The nine physical unary blocks extend leftward in register order
`[2,8,5,4,3,7,0,1,6]`. A value `v` occupies `v+1` one-cells, with zero separators.
Two zero gate cells separate the blocks from the program/padding region. The
fixed controller window has 51 cells, program origin 42, and right guard
`01111100`. Extra left padding consists of ones. The admitted frame has at
least the fixed floor of 43 program/padding cells.

The inherited unary-engine argument quantifies over every natural register
vector and every admitted padding length. An increment or conditional
decrement entered through the appropriate selector terminates, performs
exactly that arithmetic operation, preserves the finite controller word, and
returns through `readSuccess` or `readZero` with the correct outcome. Successful
operations may extend the padding; the return scans cross the resulting
arbitrary run of ones before entering the fixed window.

The proof consists of the pinned local identities with arbitrary unknown
exteriors, the scan/selector transition rules, and induction on unary block
lengths. The new table satisfies all 56 literal row hypotheses under the
physical state correspondence in `machine.json`. The preceding packet checks
the local identities and the pinned upstream engine/proof-source hashes.

Thus the finite controller audit below does not enumerate counter values.
It checks the finite part of a relation whose unbounded register component is
handled by that engine theorem.

## 4. The actual-word relation

For each arithmetic source vertex `a`, the certificate assigns a particular
51-bit word `W(a)`. All words begin with one, as required at the engine boundary.
There are 2,050 words, one per arithmetic vertex; 56 differ from the previous
compiler's canonical positive-successor word.

A pending physical configuration for `a` consists of:

1. The exact finite word `W(a)` in the fixed controller window.
2. The corresponding increment/decrement selector at the window's left exit.
3. An arbitrary admitted unary frame for the current logical register vector.

The explicit word map is a proposed certificate, not a conclusion assumed from
the search. The verifier checks every edge against the literal complete table.

### Entry

Starting at the canonical source-PC-0 word, physical root state 151, and window
origin 42, the finite controller must reach the selector of the first required
source arithmetic instruction with exactly its assigned word. Any intermediate
visit to the root state is an ordinary physical configuration; the proof does
not impose a canonical frame at that visit.

### Arithmetic returns

For every arithmetic vertex, the verifier separately starts each applicable
positive/zero return from that vertex's assigned word, at `readSuccess` or
`readZero`. The literal finite trace must reach either:

- The selector for the exact next source arithmetic instruction, after the
  checked finite pure-jump chain, with exactly that instruction's assigned word;
  or
- The halt label, precisely when the source continuation halts.

The trace must remain inside the finite window until the prescribed exit.
An exact repeated configuration, wrong selector, wrong word, wrong halt, or
window escape rejects the certificate. A finite computational cap is only a
rejection condition: every admitted phase reaches its asserted endpoint by an
explicit trace, so acceptance does not extrapolate past the cap.

The checks cover 2,979 phases: one initial entry and all 2,978 arithmetic-return
outcomes. The longest phase is 583 transitions; their total length is 441,943.
Together with the engine rows they cover 323 of the table's 324 rows. The sole
warm-unused row is `state 0 / read 0`, which starts the cold blank computation.

The frozen phase list and full trace digest agree with the independently
generated static certificate. A separate adaptive Python audit independently
reconstructs the same 2,050 pending words and 2,979 phases.

### Why the weaker entry condition suffices

The old sufficient condition required every canonical source frame to be a
valid independent entry. A blank-tape implementation only needs its actual
entry and a closed relation for all continuations subsequently produced.

The admitted warm core fails exactly one entry of the stronger diagnostic:
the artificial canonical frame for source PC 7. This does not make PC 7
unreachable, remove it from the source, or discard its effect. The actual word
carried through its continuation is explicitly checked. Imposing the obsolete
canonical PC-7 entry would require representation behavior that the simulation
never uses.

## 5. Induction and progress

The entry check establishes the first pending arithmetic relation. The unary
engine theorem executes the indicated source arithmetic operation exactly for
the current arbitrary natural register vector. The corresponding checked
return phase reaches the next pending relation or the correct halt. Induction
on source arithmetic operations therefore preserves the source state and
physical relation for every finite number of operations.

There is no unverified divergence between related configurations:

- Each finite controller phase terminates by its exact replayed trace.
- Each unary arithmetic call terminates by the all-natural engine theorem.
- Each contracted source jump chain terminates by its checked finite rank.

Every continuing pending-word cycle includes actual source arithmetic progress.
These facts give both directions of halting equivalence from canonical PC 0,
for every natural register vector and admitted padding. They also exclude an
infinite physical delay before a source halt.

## 6. Counted startup and exact seed bridge

The complete table includes a startup/helper state. Its relevant rows are:

```text
0 0 1 R 125
0 1 1 R 75
38 1 1 L 0
```

The helper replaces an old one-step erase-and-left transition in a checked
three-cell context `110`. Its five-step path has exactly the same tape result
and final state/head, and reads no exterior cell. More directly, both complete
controller certificates replay the final table with the helper present.

Literal execution from the wholly blank tape reaches, after 436,253 steps:

| Component | Exact value |
| --- | --- |
| Physical state | 151 |
| Head position | -7 |
| Logical source PC | 0 |
| Source path | `00000` |
| Logical registers | `[0,6,0,0,0,0,0,0,2]` |
| Program/padding gap | 493 |
| Padding above the fixed floor | 450 |
| Total one-cells | 515 |

The verifier starts with an empty set of one-cell coordinates and executes
every transition. It constructs the entire asserted canonical frame from the
source path, guard, gap, nine register values, and register permutation, and
requires equality of the complete finite support. This checks both blank
exteriors and excludes hidden extra blocks or spectator bits.

Separately, 383 literal source transitions from the accepted standard seed
`[0,1,0,0,0,0,0,0,0]` at PC 0 reach exactly PC 0 with registers
`[0,6,0,0,0,0,0,0,2]`, without halting. Determinism makes the future source
execution from the two endpoints identical. Removing this nonhalting finite
prefix preserves eventual halting. No broadened seed class or cofinal-search
theorem is needed.

Combining the exact blank endpoint, the all-natural PC-0 simulation, and this
source-prefix identity proves the statement in Section 1.

## 7. How the physical reduction was found

In the dense 162-state warm-parent numbering, two rows of state 39 were changed
to permit a new valid continuation encoding:

```text
39/read0: (1,R,35) -> (1,L,27)
39/read1: (0,L,21) -> (0,L,36)
```

That parent still had 162 warm states. Its sole incoming arm to state 73 was
then changed at parent `142/read0`, from `(0,L,73)` to `(1,L,21)`. Deleting
state 73 and densely renumbering produced a 161-state warm core. The new
actual-word certificate verifies that core afresh. A counted startup/helper
state yields the complete 162-state table above.

Parent numberings are explanatory provenance; all admission checks use the
final table and final physical state map. No presumed correctness of the local
mutation search is needed to replay the certificate.

## 8. Limits of the claim

The full-NF logical calibration and universal unary-engine induction are
inherited dependencies. The finite hypotheses, source refinements, startup,
and seed bridge have executable certificates, with independent replays and
written unbounded arguments. This packet does not assert that a fresh,
end-to-end Lean/PRA theorem for this exact table has been built.

It does not assert global minimality or a new PA-internal independence result.
The old NF163 quantitative simulation-overhead formula does not transfer
automatically to this table; the new controller maximum and startup length
reported here are their directly checked finite quantities.

Research credit for this reduction is R. Gutin. Historical archives and
upstream license notices retain their original bytes; the NF paper is by
R. Gutin and E. Glazer.
