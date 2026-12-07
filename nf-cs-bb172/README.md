# NF plus full Cantorian Sets

**The 172-state machine started on blank tape halts if and only if first-order NF plus full Cantorian Sets proves a contradiction.** Lean 4.35.0 also verifies the 171-state machine with one fixed mark and both 166-state proof-input recognizers. Each machine has a two-way infinite, two-symbol tape. Counts include the working states, with a separate halt label. Full Cantorian Sets says that every Cantorian set is strongly Cantorian.

| Working states | Initial tape | Lean result |
| ---: | --- | --- |
| **172** | Entirely blank | [Halting iff NF+CS derives falsum](FullNFCSAutonomous.lean) |
| **171** | The sole mark is at cell −1. The head starts at 0. | [Halting iff NF+CS derives falsum](FullNFCSAutonomous.lean) |
| **166** | Finite computable proof input F(n), ten-row program | [Some F(n) halts iff NF+CS derives falsum](FullNFCS166.lean) |
| **166** | Same F(n), distinct nine-row program | [Some F(n) halts iff NF+CS derives falsum](FullNFCS166.lean) |
| 167 | Supplied proof number with fixed right exterior (two tables) | Original release contains the written proofs and executable verifiers. The ten-row zero-input cycle is also checked in Lean. |
| 204 | Blank, earlier joint-witness table | [Earlier full-theory theorem](Historical204.lean), with twelve native-decision assumptions in its inherited finite checks |

**[Download the complete end-to-end Lean project](NF_CS_Full_Lean.zip).** Extract the archive and run `bash verify.sh NFCSRelease 2` with Lean 4.35.0 and Python 3. The source includes the literal table bindings, ordinary and special controller transfers, command semantics, numerical calculus, and its identification with first-order refutability. For the autonomous machines it also checks the startup, the unbounded direct census, and the proof that a refutation is eventually encountered. The four main theorems have exactly the three standard Lean axioms in their [axiom report](RELEASE_AXIOMS.txt).

The supplied-input convention uses the same number n for the proof stream and its external command-return budget. [The numerical project](NF_CS_166_Proof.zip) rebuilds separately with the Lean standard distribution. It includes the [pointwise theorems for arbitrary input and fuel](ProofInput166.lean).

[The original machine release](NF_CS_Three_Hour_Extension.zip) preserves the transition tables, construction history, other initial-tape conventions, failed candidates, and independent executable checkers. Inside its NF_CS_Extension directory run `python3 -B verify_all.py --parent --scanners` with Python 3 and a C++17 compiler. [The replay](replay.txt) passed all 418 file-hash checks and all 29 verification steps.

The state counts are upper bounds for the indicated tasks. The machine construction is due to R. Gutin. The full-CS interpretation uses the companion work of R. Gutin and E. Glazer.
