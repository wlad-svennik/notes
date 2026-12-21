# ZF Fusion 150 in Lean

R. Gutin · 21 December 2026

[Verified150.lean](source/Verified150.lean) connects the [300 transitions](source/machine.tm) to a first-order proof system for Zermelo–Fraenkel set theory. The shortest statement to inspect is

```lean
theorem literal_iff : Published.Halts Published.machine ↔ ZF150.Proof .bot
```

The left side starts the file's machine on a blank two-way infinite tape in state 0. The right side means that a finite Hilbert proof derives falsity from ZF. [ZFSyntax.lean](source/ZFSyntax.lean) defines the syntax, axiom instances and proof constructors independently of the machine. The variables are de Bruijn indices. Separation and functional Replacement allow arbitrary first-order formulas and parameters. Replacement allows partial functions. Choice is absent from the object theory.

## Strength of the result

The equivalence is a theorem in Lean's ambient foundations. Its two implications use different arguments.

* **ZF refutation implies halting.** [FromMachine.lean](source/FromMachine.lean) proves `Internal.from_nonhalt`. Starting with nonhalting it constructs a small membership structure satisfying all the ZF axioms. Soundness then gives `Internal.refutation_halts`. This argument uses the numerical calculus of this particular machine. It is independent of the large-universe construction.
* **Halting implies a ZF refutation.** [Realization150.lean](source/Realization150.lean) builds a point model inside Lean's universe hierarchy. The numerical rules preserve truth there and the target would equate two distinct points. This proves unconditionally in Lean that a halting witness is impossible. The implication to a ZF refutation follows by elimination of that contradiction.

This distinction matters for independence claims. The written argument for the second implication starts from consistency of ZF and passes to a model of ZF with $V=L$. The formal proof instead uses a type in `Type 1` closed under families indexed by `Type 0`. It does **not** establish the reduction over a weak metatheory, implement a syntactic translation of halting traces to ZF proofs, or prove a Gödel independence result inside ZF. Lean's axiom report alone does not convey the strength of its universe hierarchy.

## Reproduce

Use the official Lean 4.35.0 distribution, including `leanchecker`, and Python 3.10 or later. The project uses only the Lean distribution and the Python standard library. The archive contains no compiled modules. From the directory containing this README run

```sh
sha256sum -c SHA256SUMS
NJ=4 python3 build.py
python3 negative.py
```

Omit `NJ=4` for the single-worker default. The build recompiles all 147 project modules into `build/`, audits theorem dependencies and replays the modules with `leanchecker`. The optional `ZOUT` environment variable changes the output directory for both scripts. Use an empty directory for a clean build. [verification.log](verification.log) records a build and kernel replay.

The [mutation tests](negative.py) change the first transition and the first symbol of the nine-row word in temporary copies. They invoke Lean directly, bypassing the Python digest checks. Both changes must be rejected. See [negative.log](negative.log).

## Proof guide

| Stage | What to inspect |
| --- | --- |
| Literal inputs | [Published](source/Published.lean) parses the file. [Verify](source/Verify.lean) prints the executable table back to the exact input string and checks the 158-symbol [word](source/word.txt) against the nine formal rows. These equalities require no axioms. |
| Tape | [BinaryTM](source/BinaryTM.lean) defines the two tape halves, step and run. [Classic](source/Classic.lean) matches the packed interpreter for every time. Control graph accessibility allows arbitrary edge labels. It does not assert visits along the actual run. |
| Controller | [Startup](source/Startup.lean) verifies the 432,506-step initialization. [Physical](source/Physical.lean), [Correspondence](source/Correspondence.lean) and [Ready133](source/Ready133.lean) relate unbounded execution to the arithmetic search. Several reused module names carry historical numbers. The state count comes from the current table. |
| Numerical rules | [Gate42](source/Gate42.lean) defines the nine rows, their positivity guards and detachment. [Numerical](source/Numerical.lean) proves blank-tape halting iff generation of 2. [PointModel](source/PointModel.lean) proves the nonhalting characterization by point models in both directions. |
| Extracting a model | [ImagePoints](source/ImagePoints.lean) and [Maximal](source/Maximal.lean) construct a maximal congruence separating the points for 0 and 1. [Tests](source/Tests.lean), [Small](source/Small.lean) and [Codes](source/Codes.lean) give definable tests, selection, bounds and uniform subset codes. |
| Membership | [Fields](source/Fields.lean), [Bisim](source/Bisim.lean) and [Bundle](source/Bundle.lean) encode rooted graphs, identify them by bisimulation and collect a small family of them under a fresh root. [SetValues](source/SetValues.lean) defines membership on the quotient and proves five axioms. |
| Remaining axioms | [Schemas](source/Schemas.lean) translates every formula and proves Separation and Replacement. [Power150](source/Power150.lean) uses a single bound for all subset codes. [Inductive150](source/Inductive150.lean) and [FromMachine](source/FromMachine.lean) build Infinity. [ZFAxioms](source/ZFAxioms.lean) checks the object-language axioms and applies soundness. |
| Ambient realization | [Universe150](source/Universe150.lean) constructs tagged points and tables. [Stages150](source/Stages150.lean) assigns points and actions by induction on numerical names. [Realization150](source/Realization150.lean) checks the equations including the fused row and the inverse witness. |
| Additional check | [Collapse150](source/Collapse150.lean) and [ZFUniverse](source/ZFUniverse.lean) separately verify that forgetting the table annotations and taking the extensional collapse gives a ZF model. This consistency proof is independent of the direct extraction from nonhalting. |

`Fusion.verified150` includes the state and transition counts, one halting edge, target bounds, control graph accessibility, the numerical and model equivalences, the first-order refutation equivalence and nonhalting at every finite time. Its axiom dependencies are `propext`, `Classical.choice` and `Quot.sound`. The proof contains no admitted lemmas or project-specific axioms.
