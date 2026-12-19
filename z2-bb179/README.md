# Z₂ in 179 working states

R. Gutin · 19 December 2026

Start Z2_179.tm in state 0 on the all-zero two-way infinite binary tape. Each line gives state, scanned bit, written bit, move and next state. The working labels are 0 through 178. The unique transition into halt is `44 0 0 L 179`. The machine is designed to halt exactly if the recursively axiomatized two-sorted theory of full second-order arithmetic has a formal refutation.

## Read the argument

1. Z2_179.pdf gives the 16 rules, the two model constructions and the exact 247-symbol word. Z2_179.tex is the source. The equivalence is external, in ordinary classical mathematics.
2. Tape.md derives the equivalence of generation of 2 and blank-tape halting. It includes the unbounded register argument, command schedule and exceptional startup.
3. decoder/Decoder.md documents the physical construction and its restricted optimality. The word has 103 distinct forks in this tree, and 17 pairs share states. A vertex cover proves that 17 is the maximum here. This gives 86 decoder states plus 93 inherited states. The total is an upper bound with no global minimality assertion.

## Reproduce the checks

With Python 3.11 or later, run from the extracted directory

    python3 -B verify.py

The script independently constructs the oriented numerical rows and checks the copies printed in the proof sources. It verifies the complete table against the saved layout, replays startup and all enabled controller returns and reconstructs the sharing assignment. No compiler, solver, network or external Python module is needed for this check. The supplied checks.log records the expected output. The inherited machine.tm under decoder is a 130-state compiler template. The output called best.tm there is byte-identical to Z2_179.tm.

The startup simulation takes 432,108 steps. There are 3,199 nonterminal register instructions, 4,695 controller phases, 13 short transition identities, 768 ordinary register tests and 600 installation tests. The sample tests supplement the general induction in Tape.md.

For the two independent Lean 4.35.0 files use

    lean Z2Initial.lean
    lean Z2Fixed.lean

Z2Initial proves the positive-anchor equivalence and application argument given the row hypotheses. Z2Fixed proves the maximal congruence construction, the equality test, the quantified test, compilation and a comprehension theorem for the small domain given the specified algebraic inputs. The logs show the dependencies of selected theorems. No end-to-end Lean theorem about this Turing table is asserted. The links between the pieces, arithmetic interpretation, converse tree model, scheduler and unbounded tape simulation use written mathematical arguments. The Python checks alone cannot certify these steps.

## Comparison and provenance

The comparison point is [Elliot Glazer’s 242-state Z₂ package](https://github.com/elliotglazer/busy-beaver/tree/main/research-notes/z2-242-20261212). The present construction changes the calculus and uses the NF130 register backend and search code credited in Tape.md and decoder/Decoder.md. The comparison is with that specific machine. It does not establish priority or a minimum over all machines.
