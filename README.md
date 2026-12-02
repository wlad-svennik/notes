# Mathematical software and research

Research notes and computational projects in geometry, linear algebra, automatic differentiation and formal verification.

## Latest NF-family machines

**R. Gutin — 2 December 2026**

| Target theory | Working states | Literal table | Verification and scope |
| --- | ---: | --- | --- |
| NF | **162** | [NF_162.tm](nf-bb162/NF_162.tm) | [Executable certificates and unbounded simulation](nf-bb162/) |
| NF + full Rosser Axiom of Counting | **173** | [NF_AxCount_173.tm](nf-axcount-bb173/NF_AxCount_173.tm) | [Portable and Lean component certificates](nf-axcount-bb173/) |
| NF + full Cantorian Sets | **187** | [NF_CS_187.tm](nf-cs-bb187/NF_CS_187.tm) | [Executable certificates and full-CS source transfer](nf-cs-bb187/) |

These are the smallest verified implementations in this repository's
reduction series. The counts include blank-tape initialization and all
implementation machinery; the terminal halt state is separate. Each
release includes exact tables, portable verification sources, hashes and
publication replay evidence. Its README distinguishes implementation
verification, inherited written theory calibrations and theory-internal
independence claims.

Machine and reduction credits are R. Gutin. The NF paper is by R. Gutin and
E. Glazer; historical archives retain their original bytes.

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
