# NF + full Cantorian Sets: 184 working states

**R. Gutin and E. Glazer — 2 December 2026.**

This complete binary Turing machine improves the previously published 187-state implementation by three states. Its 184 working states include blank-tape initialization; the separate halt label is 184. The tape is two-way infinite, initially zero, with initial state 0.

## Exact result

The machine reaches its calibrated source frame after **9,189 literal steps**. The complete tape support and both blank exteriors were independently checked using a set of absolute one positions and a two-integer-stack implementation.

| Parameter | Value |
| --- | --- |
| Working states | 184 |
| Transition rows | 368 |
| Computation states | 183 |
| Source-root state | 183 |
| Initial transition | write 1, move left, enter state 99 |
| Source entry | PC 9, path `0010100` |
| Logical registers | `[1,0,0,0,0,1,0,0,2]` |
| Physical register order | `[8,3,0,7,1,6,5,4,2]` |
| Head position | -7 |
| Guard | `01111100` |
| Gate distance / padding | 44 / 0 |
| Total one cells | 60 |

Table SHA-256:

```text
0b3294fa1b90738eb37954cf5d0b458c24d3ce289691452aa5e9c5d2b900773f
```

Source SHA-256:

```text
d2e5d24a717180aac6ea990457311c9b192a8eb454463fbf4fab162caa1f0228
```

## Verification and proof scope

The physical packet checks **all 3,320 source entries and 4,330 arithmetic returns**, including both decrement outcomes, plus **56 literal engine rows**. Ten finite word identities hold with arbitrary unread exterior cells; 25 scan rows and 20 selector-zero rows support the written unary inductions. The accepted table uses ordinary interfaces throughout and omits no source case. All 184 labels are graph reachable from initial state 0.

The source packet is self-contained and freshly rechecked after isolated extraction. Run `python3 verify_source_binding.py --out result.json` inside it. It verifies the inherited natural-column full-CS source, the read-J probe, the positive-MODE observer, exact contextual graph comparisons, all-natural comparator refinement, and the exact admitted source preimage. The latter takes just three nonhalting source steps from admitted PC0 registers `[1,0,0,0,0,1,0,0,4]` to the observed PC9 frame. No later physical return to PC0 is assumed.

The reduction transfers the recent NF163 comparator: its 18-leaf predecessor is replaced by an 11-leaf total comparison. On input TOP=a, CACHE=c, PARAM=p and LEFT=0 it returns TOP=p exactly when a=c, otherwise TOP=0; CACHE=PARAM=LEFT=0 and the other registers are unchanged. Physical synthesis and a certified register-order transport then give the complete table.

On the inherited logical calibration and the included written source transfers, blank halting has the same full NF+CS inconsistency-search interpretation. **CS remains unrestricted: every Cantorian set is strongly Cantorian.** The packet combines executable finite certificates and written unbounded/source proofs with inherited formal components. It does **not** claim a new complete end-to-end Lean proof, or minimality of 184. The inherited v15 comparison remains the set-theoretic endpoint.

## Reproduce the complete verification

Extract `NF_CS_184_Complete_Verification.zip`, enter `NFCS184_Verification`, and run:

```sh
python3 verify.py
```

Python 3.10 or later and its standard library are sufficient. The package needs no network, stochastic search, Lean installation or external project. The archive was re-extracted into a fresh directory and all stages passed there; `publication_replay.json` records that run.

## Files

- `NF_CS_184_Complete_Verification.zip`: one-command standalone verification, exact construction witness, all source and physical checks, and the complete simulation proof.
- `publication_replay.json`: successful fresh-extraction verification summary.
- `NF_CS_184.tm`: the exact complete table, with rows `state read write direction next`.
- `NF_CS_184_Physical_Verification.zip`: final source, table, state map, exact receipts and independent physical checkers. The inherited 187-state simulation text is included specifically for its unchanged unary-engine induction; its old count/startup sections describe the predecessor.
- `NF_CS_184_185_Source_Proof.zip`: portable logical source proof and executable binding for this 184-state machine and the independently verified intermediate 185-state machine.
- `SHA256SUMS`: file integrity hashes.

The upstream engine and synthesis framework retain James Chang / FireflySentinel attribution and the included MIT license. Further reduction research is continuing; this publication records the verified 184-state checkpoint.
