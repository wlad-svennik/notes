# Fusion eight-row machines in Lean

This directory verifies the [equivalence of literal halting and finite refutation](model/) for PA, Z₂ and ZF in Lean 4.35.0. The three machines use the same proof structure. Each build specializes the eight numerical rows, the transition table, the startup trace and the controller program to its own input files.

| Directory under `../machines/` | Working states | Word symbols | Startup steps | Controller instructions |
| --- | ---: | ---: | ---: | ---: |
| PA140 | 140 | 133 | 432,506 | 1,928 |
| Z2_141 | 141 | 139 | 438,470 | 1,984 |
| ZF145 | 145 | 165 | 436,482 | 2,285 |

## The sequent theorem

[POPWIP.lean](POPWIP.lean) proves the following theorem separately against each literal machine.

```lean
FusionSequents.blank_popwip :
  NFCS.Binary.Halts NFCS.Binary.compact ⟨0,0,0⟩ ↔ FusionSequents.Proves [] (0,1)
```

The empty list means that all premises have been discharged. The initial sequent is $\vdash 0\sim0$. Each permitted row is an axiom sequent. POPWIP (Pop Off a Premise When It's Proven) uses $\vdash P$ and $P,\Gamma\vdash R$ to infer $\Gamma\vdash R$. The proof checks both directions of the translation between numerical generation and derivations, including the requirement that the proved premise has no premises of its own.

## Numerical result

In each generated `source/Numerical.lean`, the final conjunct of `FusionSearch.table_checked` is

```lean
NFCS.Binary.Halts NFCS.Binary.compact ⟨0,0,0⟩ ↔ Gate42.Generated 2
```

The machine begins in state 0 on a blank two-way infinite tape. Its working states are numbered from 0 and the halt label equals the number of working states. The theorem covers arbitrary run times. It also verifies target bounds, a unique transition into halt, and reachability of each state in the directed control graph when edge labels can be chosen freely. Actual execution on blank input follows a single deterministic path.

The arithmetic predicate in `source/Gate42.lean` is the least set containing 0, all allowed instances of the eight rows and every result of detachment. For a natural-number triple `a,b,c` the first seven rows apply when `c > 0`. The eighth also requires `a > 0`. Detachment derives `v` from `E u v` and `u`. Here `I x y = 2 * pair y x`, `E x y = I x y + 1` and `pair x y = (x+y)(x+y+1)/2 + y`. The rows are generated from `word.txt` in file order. Their literal stack execution is proved in `Gate42.literal`.

The generated name `rLast` denotes row seven and `rP` denotes row eight. The order and variable names differ by machine. In each case the extra guard applies exactly to the following row.

| Case | Eighth numerical row |
| --- | --- |
| PA140 | `E (I b c) (I (I a (E 0 c)) (E a b))` |
| Z2_141 | `E (I c a) (I (I b (E a 0)) (E b c))` |
| ZF145 | `E (I c a) (E (I b a) (I b c))` |

`FusionSearch.verified` in `source/Verify.lean` combines the result with the exact contents of both input files, the symbol count, and the action of the sole halt transition at state 44 on bit 0. The two input equalities have no axiom dependencies. The packed interpreter equivalence `Published.literal` uses only `Quot.sound`. The combined theorem uses only `propext`, `Classical.choice` and `Quot.sound` in Lean 4.35.0.

## Both directions

For each case, `FusionModel.literal_iff` equates `Published.Halts Published.machine` with the existence of a finite proof of falsity in the corresponding language. The direct table version is `halts_iff_refutation`. The sequent version is `popwip_iff_refutation`.

* `from_nonhalt` builds a model of the theory. Soundness gives `refutation_halts`.
* `has_valuation` supplies a separating assignment to the eight numerical rows. POPWIP preserves truth, so `runs_forever` excludes all blank-tape halting times. Thus `halting_refutes` follows by contradiction in the ambient logic. This argument also gives `consistent` for the formalised proof system.

These proofs use Lean's foundations. The [transfer guide](model/) explains why the equivalence alone does not establish independence over a weaker base.

| Case | Model from nonhalting | Combined theorem | Machine replay | Model replay |
| --- | --- | --- | --- | --- |
| PA140 | [PA](model/PA140/Transfer.lean) | [verified140](model/PA140/Converse.lean) | [102 modules](logs/PA140.log) | [20 modules](logs/PA140-model.log) |
| Z2_141 | [Z₂](model/Z2_141/Transfer.lean) | [verified141](model/Z2_141/Converse.lean) | [102 modules](logs/Z2_141.log) | [20 modules](logs/Z2_141-model.log) |
| ZF145 | [ZF](model/ZF145/Transfer.lean) | [verified145](model/ZF145/Converse.lean) | [104 modules](logs/ZF145.log) | [27 modules](logs/ZF145-model.log) |

The archived logs record a clean machine build and a separate transfer check against those same compiled modules. The integrated build runs the two stages in sequence, checking Points with the model modules.

## Reproduce

Use the official Lean 4.35.0 distribution with `leanchecker` on the path, and Python 3.10 or later. No extra Python or Lean packages are needed. From this directory run

```sh
python3 -B build.py
python3 -B negative_models.py
```

For one case, run `python3 -B build.py PA140`. The default is one worker. Use `JOBS=3 python3 -B build.py PA140` to compile independent modules and replay batches in parallel. The machine files in `../machines/` are the only table and program inputs. Each case uses a fresh output directory `build/<case>/`. Use `--out <new-parent>` for a second clean run. The `templates/` directory contains generator inputs with placeholders. Each build creates the complete Lean sources, recompiles every module, checks the named axiom reports, replays all project modules with `leanchecker`, and asks Lean to reject two one-byte mutations on temporary copies. The mutations toggle the first write bit and change the first word symbol independently. Logs in `logs/` include the SHA-256 hashes of the two inputs and the manifest of generated files.

To inspect a case before building, open `instances/<case>/Gate42.lean`, `Numerical.lean` and `Verify.lean`. These are excerpts from the generated source tree. To compare all emitted files after a build, run `cmp instances/PA140/sources.sha256 build/PA140/sources.sha256` for PA, substituting the appropriate case name for the other two. The model manifest is `instances/<case>/model.sha256`. It covers the extra sources copied to `build/<case>/transfer/`. To generate only the numerical and sequent sources without compiling them, run

```sh
python3 -B generate.py ../machines/PA140 example-source
cp POPWIP.lean example-source/
```

For a different pair of `machine.tm` and `word.txt` in this family, pass their directory to `build.py`. The compiler expects the same register machine, eight sequent schemata, a final row containing `C`, the common startup checkpoint and a controller layout compatible with the fixed instruction proofs. An incompatible pair can fail at generation or verification. Certificate generation by Python supplies candidate data only. Inspect the generated theorem statement and rows for each new input.

## Point quotients

For each bundled machine the build also checks its `Points.lean` against
the newly compiled `Verify` and replays that module. The theorem
`Points.literal_halts` identifies blank-tape halting with equality of
the points of 0 and 1. The files also prove the respective storage laws.

- [PA](../machines/PA140/Points.lean) proves range growth. The labelled-range lemmas
  assume names for the specified maps. The reachability lemmas state their
  closure and separation hypotheses explicitly.
- [Z₂](../machines/Z2_141/Points.lean) proves invariant-class lemmas and
  checks path extension and anchored union under explicit hypotheses.
- [ZF](../machines/ZF145/Points.lean) proves the new storage equation
  on the first point quotient. The theorem
  `Descend.Image.uniformOfSimple` proves the uniform prescription of
  Section ZF 2 for all represented maps in a simple homomorphic image
  separating the points of 0 and 1. This image is a hypothesis. The
  proof derives the off-diagonal gate law and closure under changing
  the value of a map at one point. These supply the interpolation
  and graph extension used by `Slice.uniform`. The separate lemmas
  `Slice.product`, `Slice.eraseOne`, `Slice.imageExcept`,
  `Slice.collection` and `Slice.subset` check the two-coordinate
  covering, deletion of a code, the image bound away from the
  exceptional point, the fibre bound for Collection and the subset
  test. Their statements specify the required maps, constants and tests.

[Maximal](model/Maximal.lean) supplies the simple image, [Definable](model/Definable.lean) proves formula induction, and each case's `Storage.lean` connects the quotient to its own law. The [paper](../paper/Fusion_Three_Theories.pdf) predates these transfers. It gives relative model arguments for the converse. The Lean constructions instead use ambient finite trees, countable orbits and small indexed families. The [additional negative tests](negative_models.py) check both directions of each storage law. See the [mutation log](logs/storage-negative.log).

## Guide to the proof

* `BinaryTM`, `Classic` and `Published` relate the two file readers and the binary tape semantics. `Verify` checks exact spelling by reduction.
* `Trail*`, `Startup` and `Origin` certify the blank run up to the shared register checkpoint. A concatenation lemma combines short verified segments.
* `Graph`, `Slice*` and `Closed` check the return paths for all enabled register operations. `Physical` and `Correspondence` use these checks to relate arbitrary execution to arithmetic search.
* `Actions133`, `Compile133` and `Ready133` prove soundness and completeness for the eight-row arithmetic search, including the exceptional initial stack. The number in a reused module name is historical. Current state counts are proved against each literal table.

Adapted from the [ZF Fusion 150 proof](https://github.com/wlad-svennik/notes/tree/main/zf-bb150/proof) by R. Gutin. The register controller hints derive from the accompanying finite checkers.
