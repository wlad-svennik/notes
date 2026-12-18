# Pure NF in 130 states

R. Gutin · 13 December 2026

This two-symbol Turing machine starts from an entirely zero two-way infinite tape, in state 0 at cell 0. It halts if and only if Quine's pure New Foundations (NF) proves a contradiction, according to the accompanying Lean verification from the original construction package. No AxCount or CS axiom is added to the target theory.

- [The calculus of atomic sequents](SEQUENTS.md) gives the six axiom schemata, the single inference rule and the connection to Paul Hertz's work in the 1920s.
- [Literal transition table](Pure_NF_130.tm): 130 working states (0–129), 260 transitions, terminal label 130.
- Unique halt action: `44 0 0 L 130`.
- All 130 working states are accessible in the transition graph (allowing either read symbol).
- [Saved endpoint verification log](end-to-end.txt).
- [Checksums of original release files](SHA256SUMS).

## Construction

The reduction from 131 states changes the witness from E(c,b) to E(I(b,c), I(b,c)), for c positive, where I(x,y) = (x+y)(x+y+1)+2x and E(x,y) = I(x,y)+1. The new decoder shares more subexpressions, reducing it from 38 to 37 working states. The remaining 93 working states are retained. The finite checks cover 2,420 controller phases, with 432,108 steps to the startup checkpoint.

The original full verification package identifies the literal table via `Published.file_matches` and proves the count, validity, unique halt edge, graph accessibility and blank-tape halting equivalence in `PureMachine.checked_machine` (in `proof/EndToEnd.lean`). The reported verification uses Lean 4.35.0 and leanchecker. This is an ambient-metatheory halting equivalence, not a separately established internal arithmetic transfer or a proof of minimality or consistency.

The [construction note](Pure_NF_130.pdf), [full Lean archive](Pure_NF_130.zip) and standalone table are included here. The table matches the one in the archive byte for byte. The [full theory replay log](../nf-efa-bounds-20261214/formal/reports/nf130-full-theory-build.log) records the subsequent check of the Lean development.

## Attribution

R. Gutin. Development, verification and writing used AI assistance. The earlier [NF132 research release](https://github.com/elliotglazer/busy-beaver/tree/0a48d27d6ff5535919a567d3fdd8f3d33e9c9f1b/research-notes/nf132-20261210) supplied the six-rule architecture and starting finite verification. The earlier NF+CS and NF+AxCount work supplied shared verification infrastructure. The NF paper is by R. Gutin and E. Glazer.
