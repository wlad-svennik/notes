# Audit and formal refinements of the EFA numerical-transfer draft

R. Gutin — 14 December 2026

## Scope and comparison standard

This audit began with the 39,291-byte draft `NF_EFA_numerical_bounds.md`,
SHA-256 `9b5ec46e6ec27db1dab0305b61137393914d005678e0f0ff609f057af829f2eb`.
That hash identifies the historical input; the current paper incorporates
the formal refinements recorded below. The comparison uses the primary
predecessor papers:

* E. Glazer, [December 11 numerical bounds](https://github.com/elliotglazer/busy-beaver/blob/0a48d27d6ff5535919a567d3fdd8f3d33e9c9f1b/research-notes/December-11-bounds.md).
* E. Glazer, [full Rosser Counting at 169 states](https://github.com/elliotglazer/busy-beaver/blob/691158c0bd59e13d687fecee531f5d23763fc2f4/research-notes/six-20261212/AxCount169/LOGIC.md).
* E. Glazer, [CS180 numerical proof](https://github.com/elliotglazer/busy-beaver/blob/691158c0bd59e13d687fecee531f5d23763fc2f4/research-notes/six-20261212/CS180/proof.md).

Those predecessors combine ordinary written proofs, finite executable checks,
and imported mathematical interpretations. The December 11 paper expressly
does not claim end-to-end proof-assistant certification of its numerical
independence statement. The right comparison is therefore the correctness and
uniformity of the two proof transformations, together with reproducible checks
of every changed machine component. Merely compiling a theorem in Lean's
ambient logic does not establish its provability in EFA.

The audit first supplied two Lean modules for the new algebraic steps. The
completed supplement also checks the physical extraction, field bounds,
parsing and numerical encoding for all three literal machines, together with
the pure-NF syntactic recoding. These results add formal verification to the
predecessors' written-proof standard.

## Findings

### 1. The numerical-independence lemma has the correct directions

The outer implication must convert a supplied halting history into an ordinary
target-theory refutation by an elementary proof-producing procedure. The inner
implication need only be one fixed target-theory proof of nonhalting implying
its own consistency. The draft uses these different requirements correctly.

The proof-of-consistency to refutation step is also correctly syntactic: append
the fixed proof of `Con(T) -> G`, certify the resulting finite proof of `G`,
and use `G <-> not Prov(G)`. It does not require truth or soundness of arbitrary
target-theory theorems. The premise that the target has the specified elementary
arithmetic and proof conventions is essential; recursive axiomatizability alone
would not suffice.

### 2. The bounded-certificate fallback is a valid proof transformation

The fallback in §2.3 does not assume PA soundness. If PA has a fixed proof of

    Hist(h,t) -> exists d <= B(t), Der(d,2),

and bounded search finds no such `d`, the outside procedure prints proofs of the
particular history and of the particular bounded negative assertion. Appending
the fixed PA theorem produces an ordinary contradiction in the interpreted
arithmetic. All of this is syntactic proof assembly.

For a *fixed* bounded formula, its nested bounded exhaustive evaluation and the
proof of that evaluation require a fixed number of exponential levels in the
numerical inputs. This remains elementary when `B` is a fixed-height tower.
The formula's quantifier depth is fixed; it must not grow with the candidate
proof. The draft respects this condition by fixing `Der` and `Hist`.

This reduces the resource obligation to an actual quantitative PA simulation
lemma. An unbounded equivalence `H <-> exists d, Der(d,2)` is insufficient by
itself. The literal-machine instantiation and finite record format are now
checked. `InstructionBounds` proves positive physical progress and register
bounds; `FieldBounds` controls the number of proof nodes and every numerical
field. The parser and radix encoding culminate in
`NaturalCertificateBounds.physical_natural_certificate`, which supplies one
accepted code below the explicit elementary bound in the [package README](README.md).

### 3. The pure-NF recoding must remain sorted

The draft correctly distinguishes term decoding from formula decoding; the
separate functions and their preservation properties are now checked in
`Recoding.lean` and bound to the pinned source by `SourceBinding.lean`.
An odd term code is a tester/witness constructor; an odd formula code is an
implication. Applying the term recoding indiscriminately to formulas would be
incorrect. The proposed reverse witness identity

    D(E(I(b,c), I(b,c))) = E(D(c), D(b))    for c > 0

is algebraically correct because `D` commutes with term application, the
positivity guard rules out the exceptional zero application, and the decoded
children of `I(D(b),D(c))` have the required order. There is no need for `F` and
`D` to be inverse on arbitrary raw terms. The required property is preservation
of every guarded axiom and detachment, with seed and target fixed.

### 4. The finite-split argument needed an explicit finite representation

The archived `Rising.finite` proves existence of a suitable relation. The
separate `Rising.express` describes any relation obtained by a finite sequence
of tester closures. The draft relies on a further connection: the particular
relation in the finite-split proof can be chosen in this form, uniformly for
the input list of pairs.

`FiniteSplitCertificate.lean` now checks that connection directly. It proves:

* a list of testers exists with length at most the input pair-list length;
* every tester is exactly `T(x,y)` for one of the input pairs;
* its nested closure extends the original relation and is a proper application
  congruence satisfying the base laws and every requested split;
* the distinguished pair remains inequivalent;
* the resulting relation is exactly one formula quantifying over an argument
  list of the same length and evaluating the `wrap` term;
* every additional positive equation remains true in the enlarged relation.

For two input pairs, the possible tester words are empty, either single tester,
or the two selected testers in reverse selection order. No arbitrary relation
or unboundedly chosen new tester has to be coded. For numerical carriers the
membership bound also supplies a bound on each tester's numerical value.

The classical branch in the proof tests whether the candidate enlarged
relation is universal. This is a use of excluded middle in a PA induction,
not a claim that properness is computably decidable. Once relation closure is
written as the single coded-list formula, its quantifier complexity does not
grow with the input-list length.

### 5. The delicate Counting and CS algebraic implications check out

`ExtensionAlgebra.lean` checks the following steps without any axiom
dependencies beyond its explicit hypotheses:

**Counting.** The equations

    (F(Fx))y ≈ Fx,    (Fp)y ≈ y

give the cancel law at `p`. Put `t = Fp`. If an element equivalent to a range
value `Fa` were mapped by `F` to `t`, applying the equality to arbitrary `y`
would give `Fa ≈ y` for every `y`, making the relation universal. Properness
therefore gives the required gap, even when range membership is taken modulo
the relation rather than literal equality.

**Congruence of H.** From `(Hx)y ≈ T(y,x)` and `x ≈ x'`, the two `H`-functions
agree at the single separating witness for `Hx,Hx'`. `Rising.witness` yields
`Hx ≈ Hx'`. This does not assume that the witness operation itself respects the
relation. This distinction is necessary in the equality-free universal theory.

**Diagonal CS readback.** Let `w = h(s,s)` and `u = wj`. The diagonal equation
is exactly the assertion about the tester at `RPR(su),su`. If these two tester
arguments are equivalent, congruence turns that tester into a diagonal tester,
whose action is the identity. The equation then gives `w(Hx) ≈ sx` for every
`x`. The witnesses are explicit; no coherent global choice of representatives
is needed. The same diagonal equation is preserved by enlarging the relation.

These are the sensitive steps in the proposed finite universal theories. No
counterexample or algebraic inconsistency was found in them.

### 6. The remaining first-order proof obligations are specific

The archived direct interpretations provide fixed domain and membership
formulas (`HinU.nfcDomF`, `nfcMemF`, `nfaDomF`, `nfaMemF`), rather than just an
external equiconsistency statement. This is the correct input for the inner
proof. The following ledger separates the completed numerical layer from the
ordinary first-order proof operations:

1. **Ordinary proof syntax:** an encoded NF-family proof predicate and the
   uniform finite-basis comprehension compiler, with its PA correctness proof,
   remain inputs to a complete object-language EFA verification.
2. **Interpretation proof bank:** the composed interpretation from each finite
   universal theory, including the finite translated axiom proofs, must be
   connected to that ordinary proof predicate. The algebraic constituents
   identified in this audit are checked.
3. **Numerical certificate — completed:** for each actual table, a literal
   halting history yields a natural-number derivation certificate accepted by
   the total checker and bounded by the explicit elementary expression proved
   in `NaturalCertificateBounds.physical_natural_certificate`.
4. **Ordinary refutation printer:** the finite chart theorem bank and the
   printer from these derivations to ordinary target-theory proofs remain to
   be connected to the selected arithmetic interpretation.
   `NumericalProofTransform` checks how such proof operations compose into
   the numerical-independence argument.

Choosing finitely many translated axiom proofs by first-order completeness is
legitimate in the written predecessor standard: those are fixed constants, not
an unbounded completeness procedure used by the outer printer. It does not by
itself supply the concrete proof codes needed for a mechanical implementation.

The completed numerical layer in item 3 has no assumed simulation or size
premise. The [package scope statement](README.md#relation-to-the-numerical-independence-paper)
records the remaining object-language proof-bank boundary.

### 7. The finite-Mahlo distinction remains necessary

The finite universal theory for the new CS calculus addresses the NF+CS target.
It does not establish an elementary uniform translation to refutations of the
entire finite Mahlo scheme. Its earlier own-consistency numerical bound remains
180 unless that additional transformation is provided. The draft keeps this
distinction correctly.

## Algebraic verification receipt

The two algebraic modules were compiled with Lean 4.35.0 and then independently checked
with `leanchecker`; all commands returned exit code 0.

| Module | Theorems audited | Axiom dependencies reported |
|---|---:|---|
| `FiniteSplitCertificate.lean` | 4 exported audit targets | At most `propext`, `Classical.choice`, `Quot.sound` |
| `ExtensionAlgebra.lean` | 5 exported audit targets | None |

`close_append` and the certificate structure are also checked during compilation.
Neither module contains `sorry`, `admit`, a new axiom, `native_decide`, or an
unsafe implementation. The dependency chain is the archived `Rising.lean` and
Lean's `Std`; no Mathlib or set-theoretic model library is required for these
two modules.

Source SHA-256 hashes:

    FiniteSplitCertificate.lean
    430a58517574431d1ef78f934d1449b2740dc5f9dbcc96feaa53e842fca9274d

    ExtensionAlgebra.lean
    5ef3e347a88c75dcb7d1c80399cd836f763855ca8cd942ef0eeffa8d117352fd

    archived Rising.lean
    a761732c6abbd3b72fb214c8de18ef0cbc5f7de645dbcacadbeb0e86e1a20788

The first module constructs finite witnesses for the draft's arithmetization
argument. The second verifies its specific Counting and CS equations. The
parent replay driver also checks the later numerical modules and records
all source hashes and endpoint checks in `verification.json`.

## Additional quantitative physical refinement

`InstructionBounds.lean` strengthens the archived `Wall.trace_iff` in the
direction required by the outer certificate bound. It uses the actual release
controller and its `Closed program` theorem, rather than a hypothetical
abstract simulation contract.

Its central theorem `Wall.hit_within` states: from any `Wall.active` boundary,
a physical halt at time `t` gives an abstract register-program halt after at
most `t` instructions. The proof constructs a live physical boundary beyond
any proposed live abstract prefix. Every instruction advances by a positive
number of physical steps; absorption at physical halt then rules out a live
abstract prefix of length `t+1`.

`Wall.register_bound` proves that a register initially at most `B` is at most
`B+n` after `n` instructions, directly from increment/decrement semantics.
`Wall.release_bounded_register_halt` combines these facts: a supplied physical
halt gives a halting abstract prefix of at most `t` instructions, and every
register throughout that prefix is at most `B+t`.

The source is common to all releases and takes its terminal label from the
literal machine's `NFCS.Binary.compact.states`. It has compiled and passed
`leanchecker` independently against all three releases: NF130, AxCount141 and
CS149.
Its axiom reports are limited to `propext`, `Classical.choice`, and `Quot.sound`.
Source SHA-256:

    8561d4c5a3b3ea51f40fef92710fe74ae085026ab4b9925d09316f6363e59f06

This supplies the linear instruction and register bound used by the completed
certificate chain: `PhysicalCertificateBounds` connects it to actual command
prefixes, `FieldBounds` bounds every certificate field, and the verified parser
and radix encoding give the final natural-number certificate endpoint.
