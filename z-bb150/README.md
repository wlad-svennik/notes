# Eight schemata for Zermelo set theory

R. Gutin · 22 December 2026

On an all-zero two-way tape, the [150-state binary table](machine/machine.tm) halts exactly when Zermelo set theory has a finite refutation. Z has full Separation, Foundation and inductive-set Infinity. It has neither Choice nor Replacement among its axioms.

The [paper](Z_Fusion_150.pdf) and its [LaTeX source](Z_Fusion_150.tex) give the precise calculus, both model arguments and the connection with proof enumeration. Storage works one slice at a time. Pages 5–6 show how two slices suffice for mixed relations. Pages 8–9 prove Infinity without requiring one reader to work on the entire union. The seven shared rows implement equality, pairing, composition, projections and existential tests with witnesses.

## Lean verification

[The combined theorem](proof/Converse.lean) checks the bytes of the table and program, the 150 working states, the single halt edge and the equivalence between blank-tape halting and a finite refutation of Z. Lean also proves that the machine runs forever. The [proof guide](proof/) describes the two model constructions and how the formal proof of Infinity differs from pages 8–9.

From this directory in the repository, with Lean 4.35.0 and `leanchecker` on the path, run

~~~sh
python3 -B proof/check.py
~~~

The [replay log](proof/replay.log) covers 107 machine modules and 29 model modules. The build uses the [shared Fusion proofs](../fusion/proof/) and the files in this directory. It rejects a changed table byte and a changed program symbol. The result is a semantic equivalence in Lean’s foundations. A formal proof translation over elementary arithmetic and minimality of the state count remain open.

## Files to inspect

- The [program](machine/word.txt) consists of eight postfix rows with 192 symbols. Page 2 states the formulas and page 13 gives their execution order.
- [Machine](machine/machine.tm) has 300 lines. Each gives the current state, bit read, bit written, direction and next state. Start in state 0. The sole halt edge is from 44 on zero into 150. The checkpoint after 433,500 transitions is a finite startup test.
- [Layout](machine/layout.txt) gives the chosen options, parse and wiring. The [menu](machine/db.json) contains alternatives used in the search. Only the selected alternatives enter the program. The mathematical argument concerns the specified word.
- [Controller proof](verify/Bridge.md) and [unary operations](verify/Unary.md) give the inductions for arbitrary computations. The [verification guide](verify/README.md) describes the finite checks. The ZF and NF template tables in that directory are reference inputs.
- [Search](search/README.md) describes how to rebuild the 57 states added to the 93 retained states. The longer search may vary by compiler. No random search is necessary for verification.

## Reproducing the checks

Run these commands from the folder containing this file. Use Python 3.10 or later with assertions enabled. Both Python programs use only the standard library.

~~~sh
sha256sum -c SHA256SUMS
python3 -B verify/verify.py machine
python3 -B verify/crosscheck.py machine/machine.tm machine/word.txt verify/ZF_Fusion_157.tm
~~~

The first Python program expands the rows, reassembles the binary table byte for byte, verifies startup and compares every controller path in two implementations. The rejection messages at the end are deliberate negative tests. A successful run ends in PASS. Compare with [replay.log](replay.log). The second Python program needs only the literal table, program and reference engine. Its output is [independent.log](independent.log).

To reconstruct the decoder from its parse with GNU C++20, run

~~~sh
sh search/reproduce.sh
cmp machine/layout.txt search/layout.txt
~~~

The table's SHA-256 is

~~~text
b3dea23f8f236dba590719c92ae0e58dbba0bf11c9a8ea9ffd03f0b35ef0efa5
~~~

## Sources

The common calculus, machine template and verification routines adapt [R. Gutin's Fusion work](https://github.com/wlad-svennik/notes/tree/149f332fb84dfb1ba59ae2cac7aed308d2e6c690/fusion). The graph construction develops [E. Glazer's Z194 approach](https://github.com/elliotglazer/busy-beaver/blob/c42bdcd792d222ca9397780b501e80af9118ae57/research-notes/records-20261220/Z194/paper.tex). The external consistency implication uses A. R. D. Mathias, [The strength of Mac Lane set theory](https://doi.org/10.1016/S0168-0072(00)00031-2), Introduction, Theorem 5. See pages 10–11 of the paper for the exact use of this theorem.

## Short independent inspection

Run `python3 -B audit.py` to compare the eight schemata on page 2 directly with the word and to simulate the literal binary table for 433,500 steps. This short [inspection script](audit.py) imports no project modules. Its output is [audit.log](audit.log). The full verifier also checks the exact checkpoint tape and subsequent controller obligations.

Use `python3 -B layout_stats.py` for the branch and state counts on page 12. The [layout inspection](layout_stats.py) checks each traversal of the program and header and counts the positions inspected on backward branches. See [layout_stats.log](layout_stats.log) for the expected output.
