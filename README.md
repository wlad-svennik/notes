# Mathematical software and research

Research notes and computational projects in geometry, linear algebra, automatic differentiation and formal verification.

## Latest NF-family machines

**R. Gutin · NF+CS results updated 7 December 2026**

| Theory | Blank-tape states | Prepared-tape states | Cells initially set to 1 on the prepared tape |
| --- | ---: | ---: | --- |
| NF | [159](nf-machines-159-170-181/fast-starts/NF_159.tm) | [158](nf-machines-159-170-181/prepared/NF_158_One_Mark_6.tm) | +6 |
| NF + full Rosser Axiom of Counting | [170](nf-machines-159-170-181/fast-starts/NF_AxCount_170.tm) | [169](nf-machines-159-170-181/prepared/NF_AxCount_169_One_Mark.tm) | +1 |
| NF + full Cantorian Sets | [172](nf-cs-bb172/NF_CS_172_blank.tm) | [171](nf-cs-bb172/NF_CS_171_one_mark.tm) | −1 |

The head starts at cell 0. The blank-tape counts include initialization. The
prepared-tape counts assume the marks shown. All six counts exclude the halt
state. See the [NF and NF + Counting release](nf-machines-159-170-181/) and
the [NF + Cantorian Sets release](nf-cs-bb172/) for the starting states,
proof scope and replay instructions. The latter also includes two 166-state
versions on supplied finite proof inputs. The current release gives the scope of the Lean proofs for these state counts.

R. Gutin is the author of these machines and reductions. The results PDF,
*Choice and Consistency Strength in NF and NFU*, is by R. Gutin and E. Glazer.

[Proposed edits to the Busy Beaver wiki page Logical independence](wiki/).

## Earlier NF machines and interpretation proofs

[Browse the interpretability and equiconsistency proofs](nf-bb192/interpretations/) for NF, FunctionNF, CombNF, M, MAC, M+H and NFU + Infinity. The [theorem index](nf-bb192/SET-THEORY-PROOFS.md) identifies the statements and their formal scope.

The [192-state countdown machine](nf-bb192/) halts on a blank tape exactly when first-order NF proves a contradiction. The project includes the literal machine, Lean verification, informal proof and original set-theory archive.

## C₀ and 198-state Turing machines

**[Two 198-state machines, proof reports and complete reproducible checkpoints](c0-198/README.md)**

The 11 November 2026 C₀ research includes two binary Turing machines calibrated to inconsistency of C₀, the consistency bounds Con(NF) ⇒ nonhalting ⇒ Con(NFU + Infinity), and a later reverse-interpretation report. The project README states the exact proof and formalization scope.

## New Foundations and Busy Beaver

**[New Foundations and runtime Busy Beaver at 210 states](nf-bb210/README.md)**

A 210-state binary Turing machine and an external Lean 4 proof development about NF. The project includes the machine table, theorem declarations, recorded audit results and the complete source snapshot from 5 November 2026.

The project README states the consistency and soundness assumptions separately and explains how to reproduce the recorded checks.

## Selected software

| Project | Contents |
| --- | --- |
| [Laguerre transformations](https://github.com/wlad-svennik/laguerre_transformations) | Python code and animations for Laguerre geometry. |
| [Linear algebra visualisations](https://github.com/wlad-svennik/la-vis) | A Pygame demonstration of iterative matrix dynamics. |
| [Hyperbolic Laguerre transformations](https://github.com/wlad-svennik/hyperbolic_laguerre_transformations) | Python experiments with transformations of hyperbolic cycles. |
| [Bunch–Parlett factorisation](https://github.com/wlad-svennik/bunchparlett) | A SymPy implementation of LDL factorisation for Hermitian matrices. |
| [Memoized coduals](https://github.com/wlad-svennik/memoized_coduals) | A scalar automatic differentiation experiment using codual numbers. |
