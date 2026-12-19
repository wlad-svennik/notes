# A 179-state machine for second-order arithmetic

R. Gutin · 19 December 2026

The machine starts in state 0 on a blank two-way binary tape. It reaches halt state 179 if and only if there is a finite refutation of full two-sorted second-order arithmetic, $Z_2$. Lean checks this for the supplied transition table and every finite run length.

The main theorem is [`Z179.end_to_end`](source/Verify179.lean). Its last conjunct reads

```lean
((∃ t, (run compact t ⟨0,0,0⟩).q = 179) ↔
 ∃ d : List Second.Instance, Second.check d = true)
```

The right side uses a finite list of axiom instances and a Boolean truth-table checker. The other conjuncts identify the input file, 358 transitions, 179 working states, valid targets, exactly one transition into halt and accessibility of the state labels in the control graph. Graph accessibility permits a choice of read bit at each edge. It makes no assertion that the blank run visits every label.

## Reproduce the result

Use Python 3.9 or later, Lean 4.35.0 and the matching `leanchecker` on the path. No Mathlib, external solver or supplied object files are needed. From the extracted directory run

```sh
python3 build.py
```

The script checks the two input digests, compiles every module from source, audits the theorem dependencies and replays the project modules with `leanchecker`. It writes individual logs and a dependency graph to `build/`. On a memory-constrained machine set `NJ=1`. Set `REPLAY=0` to run just compilation and the axiom audit. The included [verification log](verification.log) records compilation, the axiom audit and the successful replay of all 153 modules. An initial single-process replay was interrupted under memory pressure. The script now replays batches of at most 18 modules. For a separate, substantially more memory-intensive replay of the certificate theorem and its imports, run from the project directory after compilation

```sh
(cd source && LEAN_PATH="$PWD/../build" leanchecker --fresh --verbose Certificate179)
```

For two optional negative controls, run `python3 negative.py` after the build. It bypasses the Python hash check and asks Lean to recheck copies with one altered write bit or one altered program symbol. Both mutations must be rejected. See [negative.log](negative.log).

The release uses `propext`, `Classical.choice` and `Quot.sound`. Neither the consistency of $Z_2$ nor the correctness of the compiler is an extra axiom. The two textual identities are proved without axioms. There are no admitted lemmas or uses of `native_decide`.

## Reading the proof

| Question | Starting point |
|---|---|
| Which file and computation are meant? | [BinaryTM](source/BinaryTM.lean), [Classic](source/Classic.lean), [Literal179](source/Literal179.lean) |
| Does halting coincide with deriving the numeral 2? | [Numerical](source/Numerical.lean), [Correspondence](source/Correspondence.lean), [Ready133](source/Ready133.lean) |
| What is a refutation? | [Ground](source/Ground.lean), [Certificate179](source/Certificate179.lean) |
| Why does this present full second-order arithmetic? | [Language](source/Language.lean), [Sound179](source/Sound179.lean), [Compact179](source/Compact179.lean), [Complete179](source/Complete179.lean), [Conventional179](source/Conventional179.lean) |
| How does a refutation imply halting? | [Backward](source/Backward.lean), [FromRows](source/FromRows.lean), [Universe179](source/Universe179.lean), [Arithmetic179](source/Arithmetic179.lean), [Lower](source/Lower.lean) |
| How does halting imply a refutation? | [EndToEnd](source/EndToEnd.lean), [Realize179](source/Realize179.lean), [Define179](source/Define179.lean), [Pair179](source/Pair179.lean), [Points179](source/Points179.lean), [Read179](source/Read179.lean), [Quant179](source/Quant179.lean) |
| Does Lean itself prove nonhalting? | [Standard179](source/Standard179.lean) |

### The physical machine

[Machine data](source/machine.tm) are byte-for-byte identical to `Z2_179.tm` in [the original package](https://github.com/wlad-svennik/notes/blob/daf54e0b583deef4fb9514a118c2fc05d5fe46c7/z2-bb179/Z2_179.tm). The Git blob identifier is `2352fb02ec52645a805ccdeb8310f994d3b0e41d`. Each row gives the current state, scanned bit, written bit, direction and next state. The only halt edge is `44 0 0 L 179`. The SHA-256 digest is

```text
5fe6ab12ecd8864b61a9fce2d045caa01ae05f60a1268ffd3491b5b2e059ad34
```

The tape is represented by two naturals. The low bit of the right half is under the head. The low bit of the left half is immediately to its left. Omitted high bits are blank. Two parsers yield a row array and a packed integer. Lean proves that the runs agree. A separate printer reproduces the entire source text from the row array. The rendered sixteen rows also match [word.txt](source/word.txt).

[Startup](source/Startup.lean) checks the first 432,108 tape steps. [Physical](source/Physical.lean) and its dependencies prove the unbounded simulation, including register installation and returns. [Correspondence](source/Correspondence.lean) relates it to program execution. The scheduler and the exception at the start of enumeration are handled before passing to [Gate42.Generated](source/Gate42.lean). The target is $2=I(0,1)$. The equivalence in `Z179.table_checked` quantifies over all times.

### The two logical directions

* **From nonhalting to a model.** Failure to generate 2 separates the points named by 0 and 1. Positive representatives allow the oriented rows to induce an equivalence relation. Passing to a maximal separating congruence yields equality tests and a class of representable predicates. On the fixed points of $H$, zero is the pair $(z,z)$ and successor takes $x$ to $(w,x)$. The number domain is the intersection of the represented inductive sets. Iteration gives total addition and multiplication. The formula induction supplies full comprehension. Soundness excludes a finite refutation.
* **From consistency to nonhalting.** Finite satisfiability gives a countable two-sorted model. The number sort can be nonstandard. A point in the interpretation has a numerical tag and a represented set of marks. Pairing stores the two sets in disjoint columns. The reader can test a diagonal or read the graph of a function on pure inputs. For a universal test, take the least nonzero output tag, returning zero if none occurs. Only the numerical tag is minimized. The proof never requires a definable choice of an arbitrary set witness. Interpreting each raw name as both a point and an admissible map validates every oriented row and detachment while keeping 0 and 1 distinct.

The two implications are separate proofs in [EndToEnd](source/EndToEnd.lean) and its imports. They do not import the standard model.

### What is meant by consistency?

The proof uses the recursively axiomatized two-sorted theory, with induction and impredicative comprehension for every formula with number and set parameters. The underlying ground calculus has explicit witnesses for failed universal statements and for sets obtained by comprehension. A refutation is a finite unsatisfiable list of instances. `Second.check_correct` and `Second.finite_check` prove that the executable checker tests exactly this criterion. `Second.completeness` proves that absence of such a finite refutation is equivalent to existence of a model.

`Z179.nonhalting_iff_extensional` additionally gives the equivalence using extensional sets, arbitrary nested terms, equality in both sorts, and full formula induction and comprehension. The model quantifiers have Henkin semantics. The set domain need not contain every external subset of the number domain. The syntax here is a specific ground proof system whose soundness and completeness are proved in the package.

As a separate corollary, Lean can take the numbers to be `Nat` and sets to be `Nat → Prop`. Hence `Z179.never_reaches_179` proves that the blank run never halts. This is an external metatheorem in Lean. The package makes no claim that $Z_2$ proves its own consistency, that the reduction has been internalized in a particular weak arithmetic, or that 179 states are minimal.

### Provenance

The machine and the sixteen rules are from the linked Z₂ package. The verification adapts the existing NF-family register, controller, and enumeration proofs, including the NF130 and NF+CS work. Some inherited filenames, namespaces and lemma names retain earlier numbers. The state count in the theorem comes from the literal table. The proof uses no consistency hypothesis about NF.
