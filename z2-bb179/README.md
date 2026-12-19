# Z₂ in 179 working states

R. Gutin · 19 December 2026

The [179-state machine](Z2_179.tm) halts on a blank two-way binary tape if and only if full second-order arithmetic (Z₂) has a finite refutation. Start in state 0. Each line gives the current state, scanned bit, written bit, direction and next state. The working labels run from 0 through 178. The only transition into halt is `44 0 0 L 179`.

## End-to-end Lean verification

[**Z179.end_to_end**](proof/source/Verify179.lean) relates all 358 transitions to an [executable checker for finite refutations](proof/source/Certificate179.lean). The proof covers arbitrary run lengths. The [two implications](proof/source/EndToEnd.lean) use a two-sorted presentation with induction and full impredicative comprehension. The [extensional formulation](proof/source/Conventional179.lean) also treats equality of sets and nested arithmetic terms.

A [separate corollary](proof/source/Standard179.lean) uses the standard model in Lean to prove that the machine never reaches state 179. The equivalence is external to Z₂. Its proof is independent of that corollary.

[Browse the proof](proof/) · [Download the Lean archive](Z2_179_EndToEnd_Lean.zip) · [Read the verification log](proof/verification.log)

From this directory, with Python 3.9 or later, Lean 4.35.0 and the matching `leanchecker`, run

```sh
cd proof
python3 build.py
python3 negative.py
```

All 153 Lean modules passed kernel replay. The theorem depends only on `propext`, `Classical.choice` and `Quot.sound`. The optional [negative tests](proof/negative.log) check that Lean rejects an altered transition and an altered program letter.

## Read the argument

1. Z2_179.pdf gives the 16 rules, the two model constructions and the exact 247-symbol word. Z2_179.tex is the source. The equivalence is external, in ordinary classical mathematics.
2. Tape.md derives the equivalence of generation of 2 and blank-tape halting. It includes the unbounded register argument, command schedule and exceptional startup.
3. decoder/Decoder.md documents the physical construction and its restricted optimality. The word has 103 distinct forks in this tree, and 17 pairs share states. A vertex cover proves that 17 is the maximum here. This gives 86 decoder states plus 93 inherited states. The total is an upper bound with no global minimality assertion.

## Construction and finite checks

With Python 3.11 or later, run from `z2-bb179/` or the extracted [original verification archive](Z2_179_Verification.zip)

    python3 -B verify.py

The script independently constructs the oriented numerical rows and checks the copies printed in the proof sources. It verifies the complete table against the saved layout, replays startup and all enabled controller returns and reconstructs the sharing assignment. No compiler, solver, network or external Python module is needed for this check. The supplied checks.log records the expected output. The inherited machine.tm under decoder is a 130-state compiler template. The output called best.tm there is byte-identical to Z2_179.tm.

The startup simulation takes 432,108 steps. There are 3,199 nonterminal register instructions, 4,695 controller phases, 13 short transition identities, 768 ordinary register tests and 600 installation tests. The sample tests supplement the general induction in Tape.md.

The original archive includes the standalone lemmas [Z2Initial](Z2Initial.lean) and [Z2Fixed](Z2Fixed.lean). The [Lean archive](Z2_179_EndToEnd_Lean.zip) contains the full proof, including the unbounded simulation, both model constructions and their connection to the finite calculus.

## Comparison and provenance

The comparison point is [Elliot Glazer’s 242-state Z₂ package](https://github.com/elliotglazer/busy-beaver/tree/main/research-notes/z2-242-20261212). The present construction changes the calculus and uses the NF130 register backend and search code credited in Tape.md and decoder/Decoder.md. The comparison is with that specific machine. It does not establish priority or a minimum over all machines.
