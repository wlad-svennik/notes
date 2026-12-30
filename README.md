# Mathematical software and research

Research notes and computational projects in geometry, linear algebra, automatic differentiation and formal verification.

## NF-family machines

**Machines and reductions by R. Gutin · Updated 30 December 2026**

The companion paper, *Choice and Consistency Strength in NF and NFU*,
is by R. Gutin and E. Glazer.

### Current blank-tape machines

Each binary machine starts in state 0 at cell 0 on an all-zero, two-way
infinite tape. Lean verifies that each machine halts if and only if the
listed theory proves a contradiction. All counts exclude the halt state.

| Theory and release | Working states | Verification |
| --- | ---: | --- |
| [Pure NF](nf-bb129/) | [129](nf-bb129/machine.tm) | Lean verified [the exact table and both directions](nf-bb129/proof/EndToEnd.lean). |
| [NF + full Rosser Axiom of Counting (AxCount)](nf-axcount-bb134/) | [134](nf-axcount-bb134/machine.tm) | [Lean](nf-axcount-bb134/proof/EndToEnd.lean) and [OpenTuring](nf-axcount-bb134/replay/openturing134/Verified134.lean) verify the blank-tape equivalence. |
| [NF + full Cantorian Sets (CS)](nf-fiber-bb141/) | [141](nf-fiber-bb141/machine.tm) | [Lean and OpenTuring](nf-fiber-bb141/proof/FirstOrder141.lean) verify the exact table and the blank-tape equivalence. |

The [141-state CS machine](nf-fiber-bb141/) decodes one field per command and stores the rank in register R. A change to the reset path lets startup reuse state 125, saving one working state over the [142-state release](nf-fiber-bb142/). The [verification log](nf-fiber-bb141/first-order.log) records the kernel checks.

The [134-state Counting machine](nf-axcount-bb134/) saves one state over the [135-state release](nf-axcount-bb135/). A [change to the generator equation](nf-axcount-bb134/Calculus.md) lets the decoder share more of its program. The [search and replay instructions](nf-axcount-bb134/replay/) reproduce the machine from the earlier layout.

The [OpenTuring proofs for ten machines](openturing-machines/) verify a one-row change that preserves blank-tape halting and the final tape. The earlier [NF 130](nf-bb130/), [Counting 136](nf-axcount-bb136/) and [CS 143](nf-fiber-bb143/) tables each reach their startup checkpoint 44,298 steps earlier with this change.

The [137-state Counting variant](nf-axcount-bb137/) uses a reversed test and a shorter program.
The earlier [138-state Counting machine](nf-axcount-bb138/) includes a Lean and Nanoda certificate.

The [141-state table](nf-fiber-bb141/), the [142-state table](nf-fiber-bb142/), the [143-state table](nf-fiber-bb143/), the [144-state table](nf-fiber-bb144/), the [145-state table](nf-fiber-bb145/), the [146-state table](nf-fiber-bb146/) and the two earlier [147-state tables](nf-cs-bb147/) halt exactly when, for some natural number *n*,
ZFC plus the existence of an *n*-Mahlo cardinal proves a contradiction. For 141 states this follows by combining the blank-tape equivalence with the [finite Mahlo transfer for 142 states](nf-fiber-bb142/proof/FiniteMahlo142.lean).

The [14 December numerical transfer paper](nf-efa-bounds-20261214/NF_EFA_numerical_bounds.md)
covers NF 130, NF+AxCount 141 and NF+CS 149. Its [Lean supplement](nf-efa-bounds-20261214/formal/)
verifies elementary bounds on proof certificates extracted from halting runs.
The full EFA argument also relies on written proofs of the arithmetic translations.

### A new combinatory logic

The [143-state machine](nf-fiber-bb143/) runs forever exactly when the [seven-rule theory](nf-fiber-bb143/proof/FiberLogic.lean) has a model.
Lean proves that this is equivalent to consistency of full NF+CS. The [reader rule](nf-fiber-bb143/Proof.md) uses one witness $w$ per selector and stores the sample at $wJ$. The decoder now uses 50 states, down from 51.

### NF + SO + LO candidate

The [173-state machine](nf-so-lo-bb173/NF_SO_LO_173.tm) runs forever on the blank tape
exactly when its [twelve-rule witness calculus](nf-so-lo-bb173/proof/Rows.md) has a
point-and-map model. [Lean proves this equivalence](nf-so-lo-bb173/proof/source/Conclusion.lean).
Exchanging the two payloads in the last rule saves two decoder states.
The [comparison with NF + Small Ordinals + Large Ordinals](nf-so-lo-bb173/)
uses two written arguments through the measured theory $T_U$.

[Research note](nf-so-lo-bb173/proof/NF_SO_LO_173.pdf) · [Lean archive](nf-so-lo-bb173/NF_SO_LO_173_Lean.zip) · [Previous 175-state machine](nf-so-lo-bb175/)

### Historical prepared-tape machines

These earlier machines start with the head at cell 0 and a single 1 on
an otherwise blank tape.

| Theory | Working states | Start state | Cell set to 1 |
| --- | ---: | ---: | ---: |
| [NF](nf-machines-159-170-181/) | [158](nf-machines-159-170-181/prepared/NF_158_One_Mark_6.tm) | 0 | +6 |
| [NF+AxCount](nf-machines-159-170-181/) | [169](nf-machines-159-170-181/prepared/NF_AxCount_169_One_Mark.tm) | 78 | +1 |
| [NF+CS](nf-cs-bb172/) | [171](nf-cs-bb172/NF_CS_171_one_mark.tm) | 0 | −1 |

[Proposed edits to the Busy Beaver wiki page Logical independence](wiki/).

## Fusion machines for PA, Z₂, Z and ZF

The [30 December controller transfer](fusion-transfer/) gives **PA 139, Z₂ 138 and ZF 142** with end-to-end Lean proofs. The Z₂ and ZF reductions use Lokesh’s seven-row programs. The same change gives [LT161](fusion-transfer/machines/LT161/) and [the 172-state NF + SO + LO candidate](fusion-transfer/machines/SOLO172/). The linked [proof summary](fusion-transfer/#what-the-proofs-establish) distinguishes the formal results for each theory.

### Earlier eight-row tables

R. Gutin’s [Fusion architecture](fusion/) uses one register interpreter for
four eight-row programs. Each machine starts on a blank tape and halts
exactly when its theory is inconsistent. The halt label is excluded from the counts.

| Theory | Working states | Previous | Program | Lean replay |
| --- | ---: | ---: | --- | --- |
| [Peano arithmetic](fusion/machines/PA140/) | [140](fusion/machines/PA140/machine.tm) | [144](pa-bb144/) | [133 symbols](fusion/machines/PA140/word.txt) | [Machine](fusion/proof/logs/PA140.log) · [Model](fusion/proof/logs/PA140-model.log) |
| [Second-order arithmetic](fusion/machines/Z2_141/) | [141](fusion/machines/Z2_141/machine.tm) | [145](z2-bb145/) | [139 symbols](fusion/machines/Z2_141/word.txt) | [Machine](fusion/proof/logs/Z2_141.log) · [Model](fusion/proof/logs/Z2_141-model.log) |
| [Zermelo set theory](z-bb150/) | [150](z-bb150/machine/machine.tm) | 152 | [192 symbols](z-bb150/machine/word.txt) | [Machine and model](z-bb150/proof/replay.log) |
| [Zermelo–Fraenkel set theory](fusion/machines/ZF145/) | [145](fusion/machines/ZF145/machine.tm) | [147](https://github.com/wlad-svennik/notes/tree/5533d475d9c258d52d3a1696c6253b437b61777e/fusion/machines/ZF147) | [165 symbols](fusion/machines/ZF145/word.txt) | [Machine](fusion/proof/logs/ZF145.log) · [Model](fusion/proof/logs/ZF145-model.log) |

The sole inference rule is [POPWIP](fusion/proof/POPWIP.lean) (Pop Off a Premise When It’s Proven).
For each literal table, [Lean](fusion/proof/) proves that blank-tape halting
is equivalent to deriving the sequent $\vdash 0\sim 1$, whose numerical code is 2.
Lean 4.35.0 also proves that each literal machine halts if and only if its
theory has a finite refutation. The combined theorems are
[verified140](fusion/proof/model/PA140/Converse.lean),
[verified141](fusion/proof/model/Z2_141/Converse.lean),
[verified150](z-bb150/proof/Converse.lean) and
[verified145](fusion/proof/model/ZF145/Converse.lean).

The [model proofs](fusion/proof/model/) construct a model of each theory from
nonhalting. For the converse, explicit assignments in Lean's foundations
validate every row while separating 0 and 1, proving nonhalting directly.
A reduction over a weak base remains outside the formalisation.

[Joint paper for PA, Z₂ and ZF](fusion/paper/Fusion_Three_Theories.pdf) · [Reproduce those three machines](fusion/#verification) · [Download their Lean proofs](fusion/Fusion_Equivalences.zip)

## Zermelo set theory

The [150-state Fusion machine](z-bb150/machine/machine.tm) uses full Separation
with parameters, Foundation and inductive-set Infinity. Each reader in its
storage equation only has to work on one slice. The change cuts the program
from 196 to 192 symbols. Rewiring that program brings the decoder and comparison
from 59 states in the previous 152-state machine to 57.

[Paper](z-bb150/Z_Fusion_150.pdf) · [Proof guide](z-bb150/proof/) · [Kernel replay](z-bb150/proof/replay.log) · [Reproduce the machine](z-bb150/)

## Zermelo–Fraenkel set theory

[ZF 145](fusion/machines/ZF145/) changes only the storage sequent of
[ZF 147](https://github.com/wlad-svennik/notes/tree/5533d475d9c258d52d3a1696c6253b437b61777e/fusion/machines/ZF147).
Two successive table readings supply the argument of a stored function.
The program grows from 152 to 165 symbols, but the decoder shrinks from
53 to 51 states. The 93 fixed states and one comparison state are unchanged.

Section ZF 6 of the joint paper recovers Regularity inside the cumulative
hierarchy. Section ZF 9 explains why simply dropping $H$ from the old
storage equation fails by diagonalisation.

### Earlier Lean-verified ZF machine

R. Gutin’s [150-state ZF machine](zf-bb150/ZF_Fusion_150.tm) saves seven states
over Fusion 157. [Lean proves](zf-bb150/proof/source/Verified150.lean) that
this table halts on a blank tape if and only if ZF has a finite refutation.
[Nonhalting gives a model of ZF](zf-bb150/proof/source/FromMachine.lean)
directly from the numerical rules. The other direction uses a
[realization in Lean’s universe hierarchy](zf-bb150/proof/source/Realization150.lean).
The [proof guide](zf-bb150/proof/) explains the scope of the equivalence.

[Kernel replay](zf-bb150/proof/verification.log) · [Lean archive](zf-bb150/ZF_Fusion_150_Lean.zip) ·
[Written proof](zf-bb150/ZF_Fusion_150.pdf) · [Machine and finite checks](zf-bb150/)

## Second-order arithmetic

[Z₂ 141](fusion/machines/Z2_141/) uses a repeated table read to obtain a
nonempty invariant class. The [proof](fusion/machines/Z2_141/Transfer.md)
recovers a prescribed starting point and gives full two-sorted comprehension.
The [145-state machine](z2-bb145/) is the previous Fusion version.

### Earlier Lean-verified Z₂ machine

R. Gutin’s [154-state binary machine](z2-bb154/Z2_154.tm) halts on a blank tape
if and only if full two-sorted second-order arithmetic (Z₂) has a finite refutation.
The [end-to-end Lean theorem](z2-bb154/proof/source/Verify154.lean) connects the
exact 308 transitions to an executable refutation checker. All 148 modules passed
[kernel replay](z2-bb154/proof/verification.log) with Lean 4.35.0.

[Ten rules and proof](z2-bb154/proof/) · [Proof of the converse](z2-bb154/proof/Transfer.md) ·
[Lean archive](z2-bb154/Z2_154_Lean.zip) · [155 states](z2-bb155/) · [158 states](z2-bb158/) · [159 states](z2-bb159/) ·
[160 states](z2-bb160/) · [165 states](z2-bb165/) · [179 states, paper and proof](z2-bb179/)

## Peano arithmetic

[PA 140](fusion/machines/PA140/) represents sets by [labelled ranges](fusion/machines/PA140/Transfer.md).
It saves four states over [PA 144](pa-bb144/) and one against the
[141-state benchmark](https://github.com/elliotglazer/busy-beaver/blob/0a48d27d6ff5535919a567d3fdd8f3d33e9c9f1b/research-notes/December-11-bounds.md).

## Laver tables

R. Gutin’s [162-state candidate](lt-bb162/LT162.tm) adapts E. Glazer’s LT164
to the Z₂ decoder search. It targets consistency of IΣ₁ plus unbounded first-row
periods of the classical Laver tables. The [written argument](lt-bb162/) explains
the change to rule 1. LT162 keeps [LT163’s](lt-bb163/) 217-letter program and
reduces the decoder from 70 to 69 states. The [controller replay](lt-bb162/replay.log)
and [independent checks](lt-bb162/cross-check.log) passed. The unbounded
argument has no end-to-end formal verification.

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
| [NewfoundJSON](NewfoundJSON/) | A Python interpreter for JSON with stratified functions, configuration overlays and optional evaluation limits. |
| [Laguerre transformations](https://github.com/wlad-svennik/laguerre_transformations) | Python code and animations for Laguerre geometry. |
| [Linear algebra visualisations](https://github.com/wlad-svennik/la-vis) | A Pygame demonstration of iterative matrix dynamics. |
| [Hyperbolic Laguerre transformations](https://github.com/wlad-svennik/hyperbolic_laguerre_transformations) | Python experiments with transformations of hyperbolic cycles. |
| [Bunch–Parlett factorisation](https://github.com/wlad-svennik/bunchparlett) | A SymPy implementation of LDL factorisation for Hermitian matrices. |
| [Memoized coduals](https://github.com/wlad-svennik/memoized_coduals) | A scalar automatic differentiation experiment using codual numbers. |
