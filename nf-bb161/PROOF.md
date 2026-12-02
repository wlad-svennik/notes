# Simulation proof for the complete 161-state NF machine

**R. Gutin — 2 December 2026**

## 1. Statement and fixed objects

Let `M` be the binary machine in `NF_161.tm`, with working states `0..160`,
initial state `0`, and halt label `161`. It starts at head position zero on a
wholly blank, two-way infinite tape. Its SHA-256 is:

```text
daff75c16a3aef6badcfe85c4c4b6aca7c65787181af9d046385c875c13bacbc
```

Let `S` be the literal source in `source.sites.json`, with SHA-256:

```text
03c21443f5f8f3be0cd33ff82f00c5aacc20e9d2e2925a2b9a65ebcb2b364ae9
```

The claim proved by the following composition is:

> `M` halts from blank tape if and only if `S` halts from source PC 0 with
> logical registers `[0,1,0,0,0,0,0,0,0]`.

The unchanged inherited logical calibration identifies the latter computation
with the full first-order NF inconsistency search, including extensionality.
This reduction changes neither the source nor that calibration. References
to the NF paper are to the work of R. Gutin and E. Glazer.

The proof combines an exact finite source prefix, an exact blank-tape endpoint,
a finite controller certificate, a source-local zero invariant, and the
inherited all-natural unary-engine simulation. No bounded register experiment
is used as an unbounded simulation theorem.

## 2. Source graph and the zero invariant

The source has 2,279 leaves in a full binary tree. Its arithmetic instructions
increment or conditionally decrement one of nine natural registers; pure
jumps and a halt supply the remaining control flow. Logical register order is:

```text
CARRY, ENUM, STACK, LEFT, CACHE, TOP, PARAM, OUT, STREAM.
```

`verify.py` reconstructs the source tree and every control-flow edge directly
from the literal leaf paths and instruction semantics. Contracting pure jumps
gives 2,050 arithmetic vertices and 2,978 arithmetic outcomes. Every pure-jump
chain has checked rank at most two. A pure-jump cycle is rejected. Both
outcomes of every decrement are retained, and every arithmetic vertex is in
the abstract outcome graph from PC 0.

The one additional source fact needed by the new controller is:

> At source PC 2234, `PARAM = 0`.

Instruction 2234 is `CL TOP`, represented as a conditional decrement of `TOP`
whose positive edge returns to itself. Scanning the entire literal source
graph finds exactly two incoming edges to PC 2234:

| Predecessor | Operation and outcome | Consequence |
| --- | --- | --- |
| 2232 | `CD PARAM`, zero outcome | `PARAM` is zero on arrival. |
| 2234 | `CD TOP`, positive outcome | `PARAM` is preserved. |

PC 0 differs from PC 2234. Thus the implication is initially true and is
preserved by every literal source step. Induction proves it for every
execution starting at PC 0, for **any** initial tuple of natural registers.
There is no assumption about how many source steps execute or how large any
register becomes. The verifier checks the complete predecessor set, the two
operations and their operands, and the self-edge. It also compares them with
the separately generated zero-fact certificate.

The source-refinement proofs leading to this exact program are inherited
from the NF163 packet: a register-location transfer, an arithmetic quotient,
and the destructive-comparison refinement. The new verifier extracts and
runs that byte-identical packet, rechecks its eight stages, and requires its
final source hash to equal the hash above. The inherited logical calibration
and pinned upstream proof materials remain explicit dependencies.

## 3. Unary representation and universal engine

The physical registers extend leftward in logical order
`[2,8,5,4,3,7,0,1,6]`. A natural value `v` is represented by `v+1` consecutive
ones, with zero separators. Two zero gate cells separate the registers from
the program/padding region. The finite controller window has width 51,
program origin 42, and right guard `01111100`. Any additional left padding is
a run of ones. The frame has at least 43 program/padding cells.

The inherited engine theorem quantifies over every natural register tuple
and every admitted padding length. Entering an increment or conditional
decrement selector terminates, performs the specified arithmetic operation,
preserves the finite issued word, and returns through `readSuccess` or
`readZero` with the correct outcome. Successful operations may extend the
padding. The return scans traverse the arbitrary padding run before entering
the finite controller window.

In particular, decrementing a zero register returns through `readZero` and
preserves all register values, the issued word, and the padding. This call can
take arbitrarily many literal tape steps as frame lengths vary, but it always
terminates on an admitted finite frame.

The universal engine proof uses local identities with arbitrary unknown
exteriors and induction on unary block lengths and register-list positions.
All 56 required literal transition rows match the final table under the
physical state map in `machine.json`. The preceding packet checks the local
identities and the pinned engine/proof-source hashes. Every ordinary issued
word and the exceptional intermediate word below begins with one, so the
original engine boundary convention suffices.

## 4. The actual continuation-word relation

The supplied map assigns a 51-bit word `W(a)` to each arithmetic vertex `a`.
There are 2,050 assignments; two differ from the compiler's canonical
positive-successor word. A pending physical configuration for `a` consists
of its exact word `W(a)`, the required arithmetic selector at the left exit
of the finite window, and an admitted unary frame for the logical registers.

The word map is a proposed certificate. The verifier checks every edge
against the complete final table, independently of how the search found it.
The relation starts from canonical source PC 0. It does not require an
independent canonical physical entry at every internal source instruction.
Direct continuation words can implement source jumps without an intermediate
canonical root frame.

### Initial entry and ordinary returns

Starting with the canonical source-PC-0 word, physical root state 151, and
window origin 42, the finite controller must reach the first required
arithmetic selector with exactly its assigned word.

For every arithmetic vertex and every applicable positive/zero outcome, a
separate phase starts at its assigned word and the appropriate physical
return state. It must reach the selector for the exact next source arithmetic
instruction, after the finite pure-jump chain, with exactly the assigned
word; or it must reach halt precisely when the source continuation halts.

A trace must stay inside the finite window until an admitted engine entry
or halt. Repeated configurations, wrong words, wrong selectors, unexpected
halts, and window escapes reject the certificate. The computational cap is
only a rejection condition: each accepted finite segment is reproduced
explicitly, so acceptance requires no extrapolation beyond that cap.

### The single extra zero-engine operation

On the positive return from source PC 2234, the finite controller reaches a
different selector before the required next `CD TOP` selector. The exact
certified continuation is:

| Stage | State/head and effect |
| --- | --- |
| Start | `readSuccess` state 27, head 0, word `W(2234)` |
| After 117 literal controller steps | `CD PARAM` selector 26, head −1, an explicit intermediate word |
| After the universally terminating zero-engine call | `readZero` state 28, head 0, the same intermediate word; all logical registers and padding unchanged |
| After 111 more literal controller steps | `CD TOP` selector 20, head −1, word `W(2234)` |

The source remains at PC 2234 during this extra physical operation. The zero
invariant from Section 2 makes the operation semantically neutral. The source
`TOP` decrement preceding this return is still performed exactly once. On a
positive outcome the next source operation is again `CD TOP`; on a zero
outcome the ordinary checked phase reaches its normal successor.

The portable verifier permits an extra physical operation only at the
`PARAM` decrement selector when the expected next source PC is 2234. It
requires the leading-one engine boundary, preserves the exact word, and
resumes at `readZero`. Its final checks require exactly one such macro call
in the entire phase certificate, with provenance `return, 2234, positive`
and 117 preceding literal controller steps. Exact cycle detection also
covers the macro boundaries. The independently generated phase list must
agree with every replayed endpoint and intervening zero-operation record.

### Certificate size and row coverage

There are 2,979 source-interface phases: one initial entry and all 2,978
arithmetic outcomes. The exceptional phase splits into two literal controller
segments around the zero-engine call. Consequently:

| Quantity | Checked value |
| --- | ---: |
| Literal finite controller segments | 2,980 |
| Sum of their literal step counts | 435,760 |
| Maximum literal segment length | 431 |
| Additional zero-engine calls | 1 |
| Total controller-and-macro events | 435,761 |
| Maximum phase length in controller-and-macro events | 431 |
| Warm-covered final-table rows, including fixed engine hypotheses | 321 |
| Sole warm-unused row | `state 0 / read 0` |

The abstract zero-engine call counts as one event only in certificate
bookkeeping. It is **not** one literal Turing-machine step, and the event
total is not a runtime bound for arbitrary register values.

## 5. Induction and progress

Canonical PC-0 entry establishes the first pending relation. Assume the
physical and source states are related at a pending arithmetic operation.
The universal engine executes that source operation exactly for the current
natural register tuple. The selected finite return phase then reaches the
next pending relation or the correct halt. If that phase contains the extra
`PARAM` decrement, the source-local invariant proves it has no logical
effect; the same universal engine theorem supplies its termination and exact
frame restoration. The literal source steps preserve the invariant.

Induction therefore gives the simulation for every finite number of source
arithmetic operations, from PC 0 and any natural initial register tuple.
There is no unverified physical divergence between related configurations:

- Every finite controller segment terminates by its exact replayed trace.
- Every ordinary or extra unary-engine call terminates by the universal
  engine theorem.
- Every contracted pure-source jump chain terminates by its checked rank.
- Every continuing cycle of pending source operations makes actual source
  arithmetic progress; the extra physical operation cannot form an infinite
  silent phase.

These facts prove both directions of halting equivalence from an admitted
canonical PC-0 frame, including the absence of an infinite physical delay
before a source halt.

## 6. Counted blank startup and the exact standard-seed bridge

The final machine includes the startup/helper state. Its relevant rows are:

```text
0 0 1 R 125
0 1 1 R 75
38 1 1 L 0
```

All controller checks above use the final table with this helper present;
the proof does not assume that adding startup leaves an earlier warm table
unchanged. Literal execution from the entirely blank tape reaches:

| Component | Exact value |
| --- | --- |
| Literal machine steps | 434,905 |
| Physical state | 151 |
| Head position | −7 |
| Source PC and path | 0, `00000` |
| Logical registers | `[0,6,0,0,0,0,0,0,2]` |
| Program/padding gap | 493 |
| Extra padding above the fixed floor | 450 |
| Total one-cells | 515 |

The verifier starts with an empty set of one-cell coordinates and executes
every transition. It constructs the entire expected canonical frame from
the source path, guard, gap, register values, and physical register order,
and requires equality of the whole finite support. This checks exactly nine
register blocks and both blank exteriors; it excludes extra blocks and
spectator bits. The support also agrees with an independent literal replay.

Separately, 383 literal source steps from PC 0 and the accepted standard seed
`[0,1,0,0,0,0,0,0,0]` reach precisely PC 0 and
`[0,6,0,0,0,0,0,0,2]`, without halting. Determinism identifies the remaining
source computation. Removing that finite nonhalting prefix preserves eventual
halting. No cofinal-enumeration theorem or broadened seed-class assumption is
needed.

Combining this source-prefix identity, the exact blank endpoint, and the
all-natural PC-0 simulation proves the statement in Section 1.

## 7. Reduction history and proof scope

The preceding 163-to-162 reduction used actual issued continuation words
instead of requiring every artificial canonical source entry. A changed
continuation encoding made a decoder state removable. Simplifying that
encoding produced a 161-state running core with only one noncanonical word.
In its dense parent numbering, merging state 160 into state 149 introduced
the single proved-zero continuation above and produced a 160-state running
core. Adding the counted startup/helper produced the complete 161-state
table. All acceptance checks use the final table and physical state map;
none relies on the correctness of the mutation search or parent numbering.

The full-NF logical calibration and universal unary-engine induction are
inherited dependencies. The finite hypotheses, source refinements, source
zero lemma, startup, and seed bridge have executable certificates and
written unbounded arguments. A fresh end-to-end Lean/PRA theorem for this
exact table has not been built. This release makes no global minimality or
new PA-internal independence claim, and earlier quantitative simulation
overhead formulas are not automatically transferred to it.

Research credit for this machine and reduction is R. Gutin. The NF paper is
by R. Gutin and E. Glazer. Historical archives and upstream license notices
retain their original bytes.
