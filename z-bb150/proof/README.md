# Lean verification of Z150

R. Gutin · 22 December 2026

[Converse.lean](Converse.lean) contains the combined theorem `FusionModel.verified150`. Its two most useful consequences are

```lean
FusionModel.literal_iff :
  Published.Halts Published.machine ↔ Zermelo.Proof Zermelo.Formula.bot

FusionModel.runs_forever :
  ¬ NFCS.Binary.Halts NFCS.Binary.compact ⟨0,0,0⟩
```

The first uses the published representation of the table. The second uses its packed representation. The combined theorem also states that for every finite number of steps the state differs from 150. Lean verifies the spelling of both [machine.tm](../machine/machine.tm) and [word.txt](../machine/word.txt) against their input files.

## Reproduction

Run the following from `z-bb150` in a checkout containing [fusion/proof](../../fusion/proof/). Use Python 3.10 or later with assertions enabled and Lean 4.35.0 with `leanchecker` on the path.

```sh
python3 -B proof/check.py
```

The default is a fresh temporary build. To keep the generated sources and compiled modules, append `--out /path/to/new-directory`. Set `JOBS` to control parallel compilation of the machine modules. The model modules compile sequentially. See the [kernel replay log](replay.log) for the input hashes, theorem statements, axiom reports and tests with one changed byte in each input.

The build reuses the [Fusion generator and checker](../../fusion/proof/build.py) and its [common model lemmas](../../fusion/proof/model/). The Z-specific files here specialize the point algebra, graph interpretation and valuation. The model build imports no PA, Z₂ or ZF consistency theorem. Its syntax is [first-order Zermelo set theory](ZSyntax.lean), including Foundation, inductive-set Infinity and full Separation with arbitrary parameters. [ZAxioms.lean](ZAxioms.lean) proves soundness for the corresponding list of laws.

## From the machine to a model of Z

1. The shared machine proof identifies blank-tape halting with numerical generation of 2 and then with [POPWIP derivability](../../fusion/proof/POPWIP.lean). In [Points.lean](Points.lean), `asWritten` checks all eight rows by definitional equality, including their order and guards. The target is exactly equality of the points named by 0 and 1.
2. Under nonhalting, [the maximal congruence construction](../../fusion/proof/model/Maximal.lean) preserves that distinction. [Storage.lean](Storage.lean) shows that coordinates and actions of positive names can be prescribed independently. Fixing the coordinate of the second name restricts the reader to a slice. The proof uses this restriction throughout.
3. [Small.lean](Small.lean) and [Codes.lean](Codes.lean) construct covers of mixed products and codes for definable relations. A small class is covered by the image of one bound under a represented map. A represented section reindexes each small field inside a bound.
4. [Fields.lean](Fields.lean) and [Bisim.lean](Bisim.lean) encode rooted graphs and identify bisimilar roots. [Bundle.lean](Bundle.lean) requires an explicit common bound for the fields being combined. [SetValues.lean](SetValues.lean), [Schemas.lean](Schemas.lean) and [Power.lean](Power.lean) use that restriction for the set operations and Separation. For Power Set the same chart works for every subset of the original family. The construction needs no Replacement schema.
5. [FromMachine.lean](FromMachine.lean) assembles the axioms. [Transfer.lean](Transfer.lean) turns nonhalting into a model on a small type. Soundness now gives the implication from a finite Z refutation to halting.

## Infinity

The Lean argument differs from pages 8–9 of the [paper](../Z_Fusion_150.pdf). Both need a single bound supporting an inductive set. The prefix operation initially gives an injection missing a point only on a union of fibres.

[Orbit.lean](Orbit.lean) constructs the natural numbers internally from either an injective successor missing the origin or a successor progressing in a definable strict order. It takes the intersection of coded closed subsets containing the origin, then proves induction and the predecessor law on that intersection.

Suppose neither kind of seed exists. Any nonempty definable subfield with a definable strict partial order then has a maximal element. Otherwise represented choice gives a progressive successor. In [Comparable.lean](Comparable.lean), partial matchings between two bounds have codes indexed by one bound. A maximal matching must cover one side, since an unmatched point on each side would extend it. This compares any two fibres by coded injections.

[Inductive.lean](Inductive.lean) applies maximality again to the order of strict comparison of the fibres. The largest fibre, together with the index bound, covers the entire union by a product. In a chart for this product, prefixing a fixed label gives an injective successor that misses the chosen origin. This contradicts the absence of a seed. The graph of the resulting internal order supplies Infinity.

## Scope of the converse

[Assignment.lean](Assignment.lean) and [Tables.lean](Tables.lean) explicitly construct a valuation in Lean’s foundations. A table contains codes of maps on a family closed under pairing and containing the two possible output ranges of the switch. Every row holds, while 0 and 1 have distinct values. Consequently the target has no derivation and the machine never halts.

Thus `halting_refutes` eliminates the impossible halting hypothesis using `runs_forever`. The opposite implication uses the graph interpretation above. This is a semantic equivalence in Lean. It supplies neither a translation from a halting trace into a Z proof over elementary arithmetic nor a formalised independence bound. The relative consistency argument via Mathias in the paper is separate from this direct valuation.

All 107 machine modules and 29 model modules undergo kernel replay. The combined theorem depends only on `propext`, `Classical.choice` and `Quot.sound`.
