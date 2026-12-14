# Numerical Busy Beaver bounds from the 130-, 141- and 149-state NF machines

**R. Gutin — research draft, 14 December 2026**

**Formal verification supplement.** [Lean sources, exact theorem statements and replay instructions](formal/README.md) now accompany this argument. They check literal-history certificate extraction for all three releases, quantitative instruction and certificate bounds, the NF132/NF130 syntactic transfer, and the finite tester and extension algebraic lemmas. The supplement records the boundary between these kernel-checked components and the ordinary arithmetized proof-printer inputs used below.

## Result and status

Write `Ref(T)` for syntactic refutability in the ordinary presentation of T, `Con(T)` for its negation, and `H_k` for existence of a finite blank-tape halting history of the specific published k-state machine. Write `U(k,b)` for the ordinary numerical assertion that every halting k-state machine halts by step b. Use the proof, numeral, arithmetic interpretation and BB conventions of the December 11 and 12 numerical papers cited below.

The proposed improved bounds are:

| Target T | Previous EFA-based numerical proof | New paper transfer |
|---|---:|---:|
| NF | 132 | 130 |
| NF + full AxCount | 169 | 141 |
| NF + full CS | 180 | 149 |

For each of these three target theories the argument below gives

    EFA + Con(T) ⊢ ∀b ¬Prov_T(⌜U(k, numeral(b))⌝).

In particular it excludes proofs of an exact numeral value of BB(k). The pure result is a direct recoding transfer of the existing 132-state argument; the two extension results use new finite-universal-theory reductions of the archived model constructions. The proof combines written arithmetic transformations with the kernel-checked machine, recoding, certificate-bound and algebraic components in the formal supplement. The ordinary proof banks and uniform arithmetic compiler remain written inputs; the supplement states the exact formal endpoints and their dependencies.

The same proof extends the old Mac/BZ/BZC transfer to 130, subject to exactly its previous finite-height-model hypotheses. Conditional bounds are discussed separately in §7. In particular, the entire finite Mahlo scheme has a conditional 149-state numerical bound under Con(NF+CS); its bound under its own consistency assumption remains 180.

## 1. A modular numerical independence lemma

Fix a recursively axiomatized target T with the arithmetic and elementary proof operations used in the earlier numerical papers. Let M be a fixed k-state binary machine. It suffices to establish:

* **Outer (elementary) direction:** EFA proves `H_M → Ref(T)`, by a proof-producing transformation on a supplied halting trace.
* **Inner direction:** T has a fixed proof of `¬H_M → Con(T)`.

The outer direction need not prove an unbounded enumerator correct. The inner direction need not be an elementary proof transformation; its conclusion is a single fixed theorem whose proof code can be hardwired into an elementary transformation.

Given a proposed T-proof of `U(k,b)`, simulate M for b steps. EFA can carry out this bounded simulation (e.g. a history array with quadratic bit length in b). If it halts, the outer transformation produces a T-refutation. Otherwise the bounded history gives a T-proof that M did not halt within b steps. Combine it with the proposed upper bound and determinism to obtain a T-proof of nonhalting. Append the fixed inner theorem to obtain a proof of `Con(T)`.

The formalized second-incompleteness argument now transforms a proof of `Con(T)` into a refutation. In detail, hardwire the usual fixed proof of `Con(T) → G_T` for a Gödel sentence. From a supplied proof of `G_T`, formalized elementary proof verification produces a proof of its own provability. Append the fixed equivalence between `G_T` and its unprovability. All operations on the resulting proof records (numeral substitution, concatenation, bounded syntax verification) are elementary. Thus EFA + Con(T) excludes the original proposed proof, including nonstandard proof codes and nonstandard b. No arithmetic soundness assumption is needed. Padding gives the corresponding result for each larger fixed size.

## 2. Numerical simulations: a bounded certificate lemma

Use the actual tables and postfix words in the three release archives, not a substitute proof enumerator. For each release let `G(z)` be `Gate42.Generated z`: seed 0, guarded instances of the emitted rows, and detachment from E(u,v),u to v. Define `Der(d,z)` by `NaturalCertificateBounds.checkPacked d = some z`. This total executable checker decodes a radix and a numerical field list from d, parses one finite derivation tree, and checks its rules. A seed is tagged 0; a row is tagged 1 and records its three numerical parameters and explicit conclusion; a detachment is tagged 2, records its antecedent and consequent, and contains its two premise trees. The checker verifies the positivity guards and membership of each conclusion in the actual emitted row list. It rejects incomplete or trailing data. The target is 2. A DAG is an optional intermediate representation in the resource argument, rather than the definition of the checked certificate.

### 2.1 Literal binding and PA simulation

The relevant source layers are `Published.lean`, `Physical.lean`, `Closed.lean`, `File.lean`, `Progress.lean`, `Correspondence.lean`, `Port133.lean`, `Commands.lean`, `Batch.lean`, `Compare.lean`, `Ready133.lean`, `Actions133.lean`, `Compile133.lean`, `Bands133.lean`, and the associated store, join and fixed-field lemmas. These are numerical, finite-list and fixed-register simulations; not the higher-order set-theoretic parts of the Lean developments.

Specialize the simulations to the literal tables and their fixed number of unary registers. Encode configurations by two finite rays, a state, and a head position; use finite numerical sequence codes for the register and instruction records. Replace inductive predicates for finite paths, derivations, lists and words by existence of finite lists or trees of their constructor records. The inductions on numerical values and lengths in these source modules become ordinary PA induction. The finite transition checks, fixed controller windows, startup and interface cases are fixed numeral verifications. The arithmetic recursions on lists and projections can be implemented by number recursion, with PA proving the required termination. This gives the paper-level PA simulation, not a claim that PA has a Lean kernel or that the entire Lean proof translates into PA.

For the reverse implication specifically, `Compile133.compile` constructs for each derivation of z a word which leaves z on top, the incoming top pushed onto the stack, and zero cache and parameter. The seed uses two sweeps followed by MODE zero; a row is selected from the batch with c−1 earlier blocks starting at cache zero, then promoted; detachment compiles its implication and antecedent, then uses MAN zero and MODE at the consequent. These are finite algebraic identities, proved by induction on the supplied derivation records. A fixed suffix observes 2 if z=2. Earlier observation of 2 only shortens the run.

The loader in `Bands133.lean` is `AX(0,k+1)` for a serialized word of code k. Serialization terminates at a field at least 3, increasing that field when needed to address a sufficiently late epoch (`trailer`, `code`, `boundCode`). The exact synchronization identity is

    put(AX(0,k+1), k) = Q(k) = P(k+3, P(0,k)),

where P is the ordinary pairing function used in the source. `FixedFields.quartic` supplies the cursor synchronization. The loader makes at least as many usable stack entries as the word needs; induction using `frontAt` prevents a premature end of that word. `Bands133.containsLate` obtains the required epoch, and the completed-command and epoch inductions concatenate the finite physical segments. All quantifiers here concern numerical fields, word records, or finite histories. No bound on the runtime elementary in an arbitrary refutation is claimed or needed. We obtain the fixed PA theorem

    (∃d Der(d,2)) → H_M.                              (1)

### 2.2 Quantitative forward direction

Use the explicit bound proved in the [formal supplement](formal/README.md).
Let `B0 = FieldBounds.initialBound`, the fixed sum of the published entry
registers plus one, and define

    A(t) = 2*(B0+t+1)+2,
    B(t) = (A(t) + A(t)^(5*(2^(t+2)-1)+1) + 1)^2.

For each of the three literal machines,
`NaturalCertificateBounds.physical_natural_certificate` proves that a
blank-tape halt at time t yields a natural number d≤B(t) with
`checkPacked d = some 2`. Its arithmetic presentation is

    Hist_M(h,t) → ∃d ≤ B(t) Der(d,2).                 (2)

The total checker decodes the radix carried in d, parses the finite
derivation, checks each exact row and its guards, and checks both premises
of every detachment. Its soundness theorem yields the actual release's
`Gate42.Generated 2`. Parser and numerical encoding roundtrip theorems
are included. B is a closed elementary expression.

The proof has four quantitative stages, all covered by Lean theorems:

1. **Physical time to command count.** Every completed register instruction
   takes positive physical time. The literal startup, active controller and
   exact packed-command port give at most t+1 commands before the flag. The
   additional command accounts for the initial borrowing instruction. The
   protected bottom, reset transitions and exceptional initial payload are
   covered by the invariant.
2. **Numerical fields.** Each register in a surviving instruction prefix is
   at most B0+t+1. The certificate construction is tied to actual completed
   command states, giving the uniform bound `2*(B0+t+1)+1` on every
   serialized field, including rule parameters and detachment conclusions.
3. **Proof-tree size.** A comparison joins at most two existing proof trees.
   The quantitative `Safe` invariant gives at most `2^(t+2)-1` nodes in the
   extracted derivation. The executable certificate representation uses
   at most five natural-number fields per node, so its field list has length
   at most `5*(2^(t+2)-1)`.
4. **One natural code.** All fields are strictly smaller than A(t). The
   terminated radix encoding of a list of length L is below `A(t)^(L+1)`.
   Pairing this code with A(t) gives the displayed B(t), using the checked
   pairing estimate `pair(x,y) ≤ (x+y+1)^2`. The decoder recovers the exact
   field list and the checker needs no external radix parameter.

The same formal sources are compiled separately against each machine's
original source closure. The bound concerns the certificate extracted from
a supplied halting trace; it imposes no elementary bound on the time needed
to find a refutation. Translating these numerical/list proofs into the
ordinary arithmetic presentation is the arithmetization step described in
§2.1. This quantitative forward result is the input needed below; the
unbounded reverse simulation (1) alone would not provide it.

### 2.3 Move the outer resource bound to EFA without translating the PA inductions

The following bounded-certificate device makes the outer proof more robust. Assume PA proves (2), and that a supplied derivation d of 2 has an elementary ordinary T-proof printer (proved in §3–5). Given a supplied h of duration t, EFA searches only the finite range d≤B(t). `Der` has elementary checks on the written code. If it finds a derivation, run the printer.

If it finds none, EFA prints an interpreted PA proof of the *concrete bounded assertion* `¬∃d≤B(numeral(t)) Der(d,2)`. For a fixed bounded formula, a full exhaustive evaluation gives a proof of its value: instantiate all bounded cases, combine the local numeral-operation proofs, and use the elementary range and arithmetic verification lemmas. The quantifier depth is fixed, so the amount of work and the code of the resulting proof are bounded by a fixed-height exponential in h,t. The enormous bound is acceptable. The trace checker also prints a proof of `Hist_M(numeral(h),numeral(t))`. Append the fixed interpreted PA proof (2) and derive a T-refutation. There is no appeal to PA soundness. EFA verifies the correctness of the proof construction by bounded induction on these written records.

Equivalently one can directly annotate the supplied trace in EFA, as in the 132-state proof. The bounded-certificate argument only requires the quantitative lemma in PA; it avoids having to independently arithmetize the complete physical simulation in EFA. Both versions require the *elementary* ordinary T-printer, not arbitrary first-order completeness at the outer proof-production step.

## 3. Pure NF: 132 → 130

This transfer requires no new set-theoretic consistency-strength argument.

Use

    I(x,y) = (x+y)(x+y+1)+2x,    E(x,y) = I(x,y)+1.

Terms use I for application, 0 and 1 for the two distinguished elements, E(0,x) for the tester tag when x>0, and E(x,y) for a witness when x>0. In formula position I is equality and E implication. The even code 0 is the seed, and 2 is I(0,1). These are different syntactic sorts.

The new L row replaces the witness E(c,b) by

    E(I(b,c), I(b,c))    (c>0).

All other rows and their guards agree with NF132, including the missing final X row at a=0. See `Gate42.lean`, `rL`, `kept` and `forward`, `backward`.

### 3.1 Two syntactic proof translations

Define F and D on **terms**, by course-of-values recursion:

* Both fix 0 and commute with I and E(0,–), hence fix 1=E(0,0).
* For x>0, F(E(x,y)) = E(I(F(y),F(x)), I(F(y),F(x))).
* For x>0, D(E(x,y)) = E(snd(D(x)),fst(D(x))), with fst,snd the decoded pair projections of either an I- or E-code.

Both preserve positivity. The immediate numerical children of any nonzero code are smaller. At the special new witness we have

    D(E(I(b,c), I(b,c))) = E(D(c),D(b))       (c>0).

Extend both maps to **formulas**, interpreting an even code by translating its two term children, and an odd code by translating its two formula children. The base zero formula is fixed. Do not apply the term map indiscriminately to implication codes.

These identities send every guarded old row to the new corresponding row and vice versa (with transformed parameters), and commute with detachment. In particular the L row follows from the displayed identities, not from the maps being inverse on all raw terms. In the reverse direction the second component of an arbitrary odd witness code can be ignored. The guards c>0 and, for X, a>0 are preserved. The seed and target 2 are fixed. PA thus proves, by induction on finite proof records,

    G_132(2) ↔ G_130(2).                             (3)

For the EFA-facing use of D, the transformation is elementary: compute the values for all subcodes up to the largest raw input m, in increasing order, storing each value. If the previous maximum is v, a fixed polynomial in v+2 bounds the next value; the pair projections do not increase their input. After at most m+1 stages the values are bounded by `(m+2)^(d^(m+1))` for a fixed sufficiently large d (enlarge the base for tiny m). Formula translation by the same decreasing-subcode method incurs a fixed number of further exponentials. All guards, row identities and translated proof records can be checked by bounded induction. No general proof search or cut elimination is involved.

The syntactic statements now have direct Lean proofs in the supplement. `NF130Transfer.nf132_nf130_target_iff` binds the equivalence to the exact pinned NF132 source. The finite certificate translation preserves executable checking and exact proof-node count. `Bounds.lean` proves the concrete majorant `recode(back,n), formula(back,n) ≤ 2^(32^(n+1))`, bounds recursive visits by `2^(n+1)-1`, and bounds translated written size by `5*(2^(32^(m+1))+1)*N` for a certificate with N nodes and fields at most m.

### 3.2 Outer and inner proofs

Outer: take the finite certificate from §2. Translate it with D and apply the NF132 elementary ordinary-NF printer of December 11, §NF132, “Printing the NF proof.” The upper diagram uses a fixed finite bank of NF consequences, named term values and existential elimination. This supplies exactly the printer required by §2.3.

Inner: the existing NF132 proof proves in PA `Ref(NF) → G_132(2)`, using its fixed interpretation and the finite-basis proof compiler. Compose this with the forward implication of (3) and (1). Translate the resulting fixed PA proof into NF using the earlier arithmetic conventions. It gives `NF ⊢ ¬H_130 → Con(NF)`. Apply §1.

Consequently, with the same imported mathematical inputs and paper-proof standard as the 132 result, the new EFA-based numerical bound is **130**.

## 4. A finite algebraic reduction usable for both extensions

Here we avoid attempting to arithmetize an infinite saturated quotient, a higher-order model existence theorem, or external equiconsistency. We only need a finite first-order proof compiler in PA.

Let the language of a fixed universal theory V consist of application, K, the constants S,Q, a witness operation h, and a binary relation ≈. Work in equality-free first-order logic, using ≈ as a predicate. This distinction matters: h need not respect ≈. Put

    T(x,y) = Q(Kx)y,   e = T(Q,Q),
    L(x,y) = T(x h(y,x), y h(y,x)).

The base axioms are precisely `Rising.Cong`, `Rising.Laws`, `Rising.Split` and properness as `e not≈ Ke`:

* ≈ is an equivalence relation and respects application;
* Kx y ≈ x, and S u v x ≈ u(Kx)(v x);
* T(x,x)u ≈ u;
* L(x,y)(u x) ≈ T(x,y)(u y);
* for each x,y, either x≈y, or T(x,y)u≈T(x,y)v for every u,v;
* e is not equivalent to Ke.

All these sentences are universal, including the split written with u,v universally quantified. K congruence follows from the witness principle `Rising.witness`, so no congruence of h is imposed.

### 4.1 Base numerical structure and finite split

For a particular extension assume no derivation of 2. Work on positive raw term codes in the archive's mirrored convention (`Fresh.mirror`, `Fresh.tr`, `Cascade`, `Loose.sig`), with relation R given by derivability of the corresponding atom. The mirror is a primitive recursive recoding swapping the two children of each I/E constructor and fixing 0 and 1. All the laws of the base theory except splits follow by `Weak143.fromRaw`, `cg`, `laws`, `proper`. The proof of these facts is by fixed algebraic derivation templates from the six rows; the templates work for arbitrary positive codes. Thus PA proves these statements about its numerical derivation relation. For the extra positive equations use §5 or §6 below.

For a designated pair x,y, put t=T(x,y), and define

    D_t(a,b) iff ∀u R(t(u a),t(u b)).

The `Rising.expand` algebraic lemma shows that D_t is an application congruence containing R; the lens law ensures D_t(x,y). If D_t is proper, enlarge R to D_t. Otherwise retain R: using u=e in universality of D_t proves that T(x,y) is constant modulo R. Hence this pair satisfies the split. A proper congruence satisfying the base laws cannot equate e with Ke, since applying these to arbitrary arguments would make it universal. Previously secured splits and extra positive equations persist under enlargement. This is the finite-split construction of the earlier 132-state paper, also in `Rising.finite` and `Rising.express`.

To see why the construction works in PA, code a finite list of testers t_i. The relation after the selected enlargements has the single arithmetic definition

    ∀ positive u-list of the same length:
      R(wrap(t-list,u-list,a), wrap(t-list,u-list,b)),

where wrap nests the applications t_i(u_i(–)). Ordinary induction on the input list of pairs establishes existence of a list of testers giving a proper congruence and all the required splits. Properness is handled by excluded middle in the induction proof, not by an algorithm deciding it. The relation formula remains fixed as the list grows. This works for internal lists of arbitrary length.

### 4.2 Refutations of V imply generation of 2, in PA

Add the indicated extra *universal positive equations* to obtain V_T. Given a refutation of this fixed universal theory, PA can eliminate its first-order cuts and extract a finite propositionally contradictory ground instance list (equivalently use Herbrand's theorem in its syntactic form). Cut elimination for pure first-order finite proofs is PA-provably total; there is no elementary bound on this step required. One may use the ordinary rank-and-height induction on cut elimination, with a recursive tower bound. This is an inner PA argument only.

Evaluate the finitely many ground terms on the positive numerical codes. For every occurrence of a split axiom in the list, record the pair of evaluated x,y. Apply §4.1 to this finite list. Its relation makes every ground axiom instance true, including all extra equations. By finite induction and excluded middle obtain a truth vector for the finitely many ground ≈ atoms. It contradicts propositional unsatisfiability. Thus, uniformly in PA,

    Ref(V_T) → G_T(2).                              (4)

### 4.3 Turn the interpretation into an internal proof transformation

The mathematical interpretations described below give fixed first-order domain, equality and membership formulas for T inside V_T (after quotienting the applicative relation by ≈). Only the finite basis of stratified comprehension is required in the proof transformation.

Use the finite-basis compilation in the December 11 NF132 proof: normalize a written stratification, lift each variable to a common type using iterated singleton images, form atomic relations by homogeneous pair/diagonal/projection and membership-lift templates, use Boolean operations and existential projection, restrict coordinates to their lifted domains, take the parameter slice, and undo singleton lifts. Each operation has a fixed finite comprehension proof template. PA induction on the stratification and formula verifies compilation into the fixed basis. Extensionality and the extra Counting/CS axiom require only finitely many additional templates. The analogous finite-closure and proof-template construction is also used in the older Counting/CS numerical papers.

For each axiom of this finite basis, fix an ordinary V_T proof of its translation. Its existence follows from the mathematical interpretation in **every** V_T model by ordinary first-order completeness. Fix also proofs of the finitely many domain, equality and logical interpretation obligations. Completeness is used only once, to choose these finitely many fixed proofs; it is not used as an elementary printer for variable input. Translation of any coded T derivation now uses just the hardwired proofs and the uniform comprehension compiler. PA verifies it by induction on proof records, giving

    Ref(T) → Ref(V_T).                              (5)

Combining (1),(4),(5) and interpreting PA in T yields the inner proof of §1. The chief point of the construction is that external consistency equivalence, even when Lean-proved, is not a substitute for (5).

## 5. Full Rosser Counting: 169 → 141

### 5.1 The extra finite algebraic equations

The 141-state release uses the same six-rule skeleton with generator *term code* I(0,1), and reserves term code 1 for the Counting map F. Add constants F and p to V. Use the positive raw representatives `AxCode.nameF` (=1) and `AxCode.slot` (= mirrored H(1)). The two additional universally quantified equations are

    (F(Fx))y ≈ Fx,       (Fp)y ≈ y.                  (6)

They are precisely the base equations established by `AxLower.lean`, `baseRow` and `baseHit`, from `Gate42.steprow` and `hitrow`. Both hold on all positive codes, with the required guards; the second uses the c=1 instance. The reversal of the printed equation is covered by symmetry. They are preserved by all the finite congruence enlargements in §4.

In a V_AxCount model quotient by ≈, discard h, and take the extensional applicative structure given by the lens and split laws. The witness lemma gives extensionality and well-defined K; S and Q give the basis/tester construction of `WeakCalibration` and `ArbitraryBooleanFNF`. Equation (6) implies the readback law on the range D of F, with argument p. Its range contains Fp, which is an identity element. No element of D is carried by F to Fp: if F(Fv)=Fp, applying both sides to arbitrary y in (6) makes Fv equal to every y, contradicting nontriviality. This is exactly the cancel/gap hypothesis in `CountingReadback.of_cancel`.

The archived `JJ203Range` and `FnCount` constructions turn this into a strongly Cantorian Dedekind-infinite set and the full Counting principle, not a principle restricted to standard numerals. Their membership structure uses the fixed Boolean-valued function interpretation (`ArbitraryBoolean.fnStructure`, FNF.Mem) and Frege Infinity. Use the direct interpretation of pure NF+Counting in NFU+Infinity+Counting in the nested `NF_CS_Full_Lean/lean/NFUCountInterp.lean`, `HinU.nfcDomF`, `HinU.nfcMemF`, `nfcTranslation`, `nfcModel_models`. In particular one need not use the merely equiconsistency-form conclusion of `CountingReadback.pure_of_counting`; use the fixed domain and membership formulas. The compositions give the interpretation required in §4.3. This proves the inner direction for NF+AxCount at 141, subject to the archived mathematical interpretation and the finite-basis compiler.

### 5.2 Elementary upper printer

The relevant upper chart is `KPure.lean`, `KRelabel.lean`, `RowRelabel.lean`, `SwapKit`, `KCode`. The chart exists in every NF+AxCount model. The application/constant-function and tester graphs are given by the fixed stratified graph formulas; the re-labelled application uses the fixed swap and graph formulas, and the selector is patched at the Counting label. The Counting hypothesis supplies the map with the two fixed chart laws. Use the actual generator JF and label F, not the pure-NF generator A at code 1.

To obtain the elementary syntactic printer, formulate the fixed first-order chart theorem with existential parameters and with the application, constant-function and tester graphs replaced by their defining formulas. Its finite assertions are totality/functionality, the six row laws, the two extra Counting laws, JJ=J, J≠F, and the existence of separating arguments for unequal functions. Fix an ordinary NF+AxCount proof of this one chart theorem (or of the finite bank of its component assertions). This use of completeness is independent of the input derivation. It is justified by the upper chart construction, not by the endpoint statement alone.

For a supplied derivation, collect the distinct term codes and all their subterms in dependency order. Give each a shared value variable. For application and tester tags use the fixed graph existence and functionality assertions. At a witness E(c,b) with c>0 choose a single separating argument for that raw code if the two functions differ, arbitrary otherwise. The L law follows from equality at the shared witness and the on/off tester laws, including the equal-input case. Every other emitted instance has its fixed equality/propositional template. The two new equations use the Counting chart laws. Detachment is ordinary propositional inference. The final atom says J=F, contradicting their inequality.

Eliminate the existential term values in reverse order, using the fixed local existence proofs and cutting on the diagram assertions. Finally eliminate the common chart parameters. This is exactly the proof-printer mechanism used for pure NF132. The cuts involving quantified formulas have fixed bounded rank; any growing propositional cuts are on named equalities or their Boolean combinations. For a supplied written derivation of length m with largest term code n, the subcode table has at most n+1 entries per sort; expanded binary term/formula trees have at most 2^(n+O(1)) nodes by strict decrease. Printing the named diagram, instantiating the finite bank, freshening variables and unfolding the finite proof DAG cost a fixed number of additional exponentials. EFA can check every syntactic operation by bounded induction. This gives the outer printer for §2.3 without applying unrestricted completeness or arbitrary-rank cut elimination to its input.

Thus §1 gives the proposed **141-state** own-consistency numerical bound for full NF+AxCount.

## 6. Full Cantorian Sets: 180 → 149

### 6.1 Finite algebraic theory V_CS

Use the six-row base with its original generator A. Extend V by a unary H and a constant j, evaluated on positive raw codes by `DiagonalCS.slot` and `Loose.j`. Add

    j(Hx) ≈ Kx,        (Hx)y ≈ T(y,x).               (7)

The raw equations follow from `Weak.jh` and `Weak.testx`. For each s, let

    w = h(s,s),   d = s(wj),
    R_s(v) = s(Hv),   P_s(v) = s((v s)j),
    y = R_s(P_s(R_s(d))).

Add the single universally closed equation

    T(y,d)(s x) ≈ w(Hx).                            (8)

This is the universal finite-language form of the diagonal CS row. In `DiagonalCS.baseCS`, raw zero occurs at the two argument sites. `ArgZero.argZero` proves the replacement of either by the positive representative j for all positive functions. The necessary propagation through H is legitimate: (7), application congruence, and the witness principle show that H respects ≈. Indeed x≈x' implies their H-functions agree on every positive argument, and the designated witness applied to those two H-functions then gives their equivalence. Thus the raw positive-code structure satisfies (8). The positivity guards on the final CS row are respected (s and x are positive). Every added axiom is a universal positive equation, hence preserved by the finite split in §4. No congruence for h has been used.

In the quotient of a V_CS model, h(s,s) is a representative-dependent witness; choose a representative of s when using (8). Let u=wj. If the readback test R_s(P_s(R_s(su)))=su succeeds, the tester in (8) acts as identity by the diagonal law. Hence for every x we obtain w(Hx)=sx. This yields `DiagonalCS.LocalLaw` with u,w. It does not require a choice of separating witnesses globally in the interpreted set theory.

As in `FullH.consistent`, the quotient is extensional with the fixed Boolean basis supplied by the split. The H operation is representable by the fixed applicative term S Q(Kx): the composition law gives its action (7), and extensionality gives equality of the functions. If (Hx)y is the identity tester, the split and nontriviality imply x=y. These are the exact hypotheses used in `DownRead` and `FNF.CountSet.RPR.all_cantorian_of_readH`. They imply the strong-Cantorian property of every Cantorian set in the fixed membership interpretation. The result is NFU+Infinity+CS. Use the fixed direct interpretation of pure NF+CS in that theory in the nested `NF_CS_Full_Lean/lean/NFUCantorInterp.lean`, `HinU.nfaDomF`, `HinU.nfaMemF`, `nfaTranslation`, `nfaModel_models`. This supplies the finite interpretation of §4.3 instead of using the endpoint's external consistency argument. The finite-split and finite-basis proof transformations give the inner theorem at 149.

### 6.2 Elementary upper printer

Use `PureH.markedAlgebra`, `ReadLift.readSingleLaw` and `DiagonalCS.upper`. In every NF+CS model there is the fixed applicative chart, with failure label J, plus the assertion that each s has a w satisfying `DiagonalCS.Single` for all x. The latter is an ordinary first-order assertion in the graph-defined chart, not a new comprehension or choice scheme. Fix an ordinary NF+CS proof of the finite chart theorem as in §5.2.

Name subterm values in dependency order. For an off-diagonal witness term E(c,b), choose an argument separating the two functions if their values differ, arbitrary if their values coincide. For a *syntactically diagonal* witness E(c,c), choose a w satisfying the fixed `Single` assertion for the value of c. Such a w is unconstrained by the separating-witness implication because its two arguments are equal. These choices are made once per raw term code, and only for the finitely many terms in the supplied derivation. They require no global choice function. A pair of syntactically different codes with the same value may use an ordinary arbitrary witness. The CS row uses only the literal diagonal witness code and its `Single` law. The six base row templates, the single additional CS row template, and detachment now give the final contradiction J=A. The same reverse existential elimination, elementary size bounds and bounded proof verification as in §5.2 establish the required printer.

Apply §2.3 and §1 to obtain the proposed **149-state** numerical bound for pure NF + full CS, with its own consistency hypothesis. The theorem is about full Cantorian Sets, not just the well-orderable case.

## 7. Cross-theory transfers and their scope

**Mac, BZ, BZC (130).** In the pure-NF certificate-found branch, the reverse recoding followed by the original NF132 printer preserves the fixed-bank, bounded-quantifier-cut property. Consequently the old restricted-cut and finite-height model printer applies without a new rank estimate depending on the input history. In the bounded-certificate-absent branch, the contradiction is already printed from concrete arithmetic computations and the fixed PA proof of (2) using the interpreted arithmetic in Mac. The inner PA proof of Ref(NF)→H_130 can be used in place of its NF132 counterpart. Thus the old Mac argument and its BZ/BZC finite-template comparison give the improved bound, with the same mathematical hypotheses as the existing 132 proof. No new uniform conservation result is assumed.

**PA (conditional 130).** In the previous conditional NF argument replace the old fixed PA implication `¬H_132→Con(NF)` by `¬H_130→Con(NF)`. Under Con(NF), the new elementary NF printer excludes a halt. The same arithmetic interpretation/proof translation then gives the conditional PA bound (and the corresponding weaker-theory transfers to which the old proof applies). This does not improve the direct PA bound under Con(PA) alone. For the other conditional rows, use the relevant earlier internal consistency comparisons, not equiconsistency alone.

**Zermelo (conditional 141).** The earlier 169-state Counting proof uses a fixed NF+AxCount proof of Con(Z) and interprets the numerical PA implication in Z. These fixed comparisons can be reused: Z has a proof of `¬H_141→Con(NF+AxCount)→Con(Z)`. Con(NF+AxCount) excludes a halt by the new outer printer and implies Con(Z) by the elementary old proof transformation. The numerical proof-printer/diagonal argument now gives 141 for Z under this stronger consistency assumption. The direct Z bound under Con(Z) alone is unchanged.

**ZF/ZFC (conditional 149).** Analogously, the fixed proof of ZF/ZFC consistency from the CS theory, with the usual coded-proof comparisons, and the new numerical PA implication give a conditional 149 bound under Con(NF+CS). This is not a direct 149-state own-consistency proof for ZF/ZFC.

### 7.1 Finite Mahlo scheme: conditional 149 under Con(NF+CS)

Let S be pure NF with full CS, and let M be ZFC with a separate axiom asserting
an n-Mahlo cardinal for each finite n, with order zero meaning inaccessible.
The additional conditional conclusion is

    EFA + Con(S) ⊢ ∀b ¬Prov_M(⌜U(149, numeral(b))⌝).

Thus the numerical bound for the entire finite Mahlo scheme is **149 under
Con(NF+CS)**. This also excludes proofs of exact numeral values of BB(149).

The new argument above supplies the elementary outer transformation
`H_149 → Ref(S)` and the fixed PA theorem `Ref(S) → H_149`.
The [old lower comparison](https://github.com/elliotglazer/busy-beaver/blob/77450d821cd2cfb3ef25f144534ccd460480517b/research-notes/nf-manuscript-audit-181.md#the-lower-comparison)
translates M-refutations into refutations of NFU + Dedekind Infinity + full CS.
Its axioms in turn have a fixed interpretation in S, using the all-sets
instance of NFU and the fixed Dedekind-Infinity theorem. This gives a translation

    Ref(M) → Ref(S).                                (9)

For this conditional corollary, the resource bound on (9) must be made
explicit. The cited audit states its correctness in PA; that statement alone
does not imply correctness in EFA. Its construction, however, uses fixed
formula and proof templates. The Mahlo argument has fixed proofs of its base
and successor step with a numerical parameter. To handle a requested order n,
append n instances of that successor proof, retaining references to earlier
derivations. Build the proof diagram first, apply each fixed interpretation
once to the resulting syntax, and expand shared references once at the end.
The first-order translations recurse on written formulas and use fixed
templates for the logical rules and interpreted axioms; comprehension
instances carry their translated proofs. The final NFU-to-S step uses fixed
axiom proofs.

The supplied proof code bounds its written length, the number of distinct
parameter names and all explicitly requested numeral indices. Instantiating
the templates, freshening variables, translating formula trees and expanding
the resulting finite proof diagram therefore have a fixed-height elementary
bound in that code. EFA verifies their local syntactic correctness by bounded
induction on the written records. No variable-rank cut elimination is used in
this direction. Consequently (9) is available as an elementary refutation
printer, and EFA proves `Con(S) → Con(M)`.

Since M contains PA, it proves both `¬H_149 → Con(S)` and
`Con(S) → Con(M)`. Composing these gives a fixed M-proof of

    ¬H_149 → Con(M).                               (10)

Now take a proposed M-proof of U(149,b) and simulate the literal machine
through b moves. A halt gives an S-refutation by the new outer printer.
Otherwise the finite surviving history can be verified inside M; the
proposed upper bound then gives an M-proof of nonhalting. Append (10) to
obtain an M-proof of Con(M). The ordinary elementary second-incompleteness
proof transformation gives an M-refutation, which (9) converts to an
S-refutation. Both branches contradict Con(S), and all operations on the
outside are elementary in the supplied proof and b.

This uses the existing lower comparison in the direction
M-refutation-to-S-refutation. It does not need a new elementary transformation
from the 149-state CS chart to a finite-order-Mahlo refutation.

### 7.2 Finite Mahlo scheme: 180 under Con(M)

Under only Con(M), retain **180**. To obtain 149 with that assumption one still
needs the opposite elementary outer transformation: from the new CS chart
derivation, or directly from a supplied 149-state halting history, to an
M-refutation. The old 180-state numerical paper has a particular finite-height,
variable-order Mahlo printer for its own chart. The conditional argument in
§7.1 does not supply that printer for the new chart.

The [return comparison](https://github.com/elliotglazer/busy-beaver/blob/77450d821cd2cfb3ef25f144534ccd460480517b/research-notes/counting170-cs181.md#return-to-pure-nf-with-cs)
in PA permits variable-rank cut reductions on arbitrary S-refutations.
External equiconsistency, or this PA comparison alone, does not supply the
elementary outer resource bound required under Con(M). The two entries are
therefore **149 under Con(NF+CS)** and **180 under Con(M)**.

## 8. Replay evidence and limitations

The standalone Python checkers from the three original ZIP archives were re-run on the actual machine and word files. All completed successfully. Their checks verify the finite controller closure, startup, table validity, sampled data cases and algebra, and the binding to the generated Lean data files. The formal supplement additionally rebuilds the original numerical Lean proofs and the new quantitative endpoints, then runs the standard independent `leanchecker` on every target. All three clean builds passed with Lean 4.35.0. The original full NF130 and AxCount141 theory calibrations also passed compiler and `leanchecker` replays (277 and 352 source modules). The CS149 full archive replay was interrupted after its last progress report of 450/492 modules. The [original endpoint receipt](formal/reports/original-endpoints.json) separates these replay outcomes from the completed numerical supplement checks. The [verification receipt](formal/reports/verification.json) records source hashes, archive and literal-table hashes, the checked modules and their axiom audits.

| Machine | SHA-256 of literal table | startup steps | register instructions | controller phases | exits/gates |
|---|---|---:|---:|---:|---:|
| NF130 | e940213094bc0a60429cc3e965d118ac7a3dfc78afa2c1d3894c4de59af09584 | 432108 | 1645 | 2420 | 2443 |
| AxCount141 | b9caf3fb57acb1cf2e65cefa69305e78e54a4318ec9e9516a2e62016b3c17aa2 | 431118 | 1816 | 2670 | 2699 |
| CS149 | 7afa089bd07341cd3d8506fe00093bca898ceb6babf85b9065188a81e079a3d9 | 431118 | 2176 | 3199 | 3229 |

Each controller has a longest finite window phase of 333 steps and one halt route. The replay JSON files record the detailed outputs.

The new Lean proofs establish the literal-history-to-bounded-natural-certificate implication (2) for all three tables, including instruction counts, proof-tree sizes, numerical fields, serialization and code bounds. They also establish the sort-correct NF132/NF130 transfer against the pinned predecessor source, the finite tester list and preservation lemmas, and the Counting/CS algebraic equations. The numerical-independence argument is factored as a checked composition of explicitly specified proof-code operations.

The mathematical imports remain the original NF132 ordinary proof printer, the archived applicative chart constructions, the direct NFU-to-pure interpretations and the fixed finite-basis comprehension compiler. The remaining arithmetic work is the ordinary first-order proof banks and uniform finite-basis/compiler instantiation for the composed extension interpretations. The distinction between these written inputs and the completed kernel theorems is stated once in the supplement's [exact scope](formal/README.md#relation-to-the-numerical-independence-paper).

## Sources

* [NF130 release](https://github.com/wlad-svennik/notes/tree/main/nf-bb130), especially the original proof ZIP and literal table.
* [NF+AxCount 141 release](https://github.com/wlad-svennik/notes/tree/main/nf-axcount-bb141), original proof archive and nested direct interpretations.
* [NF+CS 149 release](https://github.com/wlad-svennik/notes/tree/main/nf-cs-bb149), original proof archive.
* E. Glazer, [Numerical Busy Beaver bounds for NF132, ZF159 and PA141, 11 December 2026](https://github.com/elliotglazer/busy-beaver/blob/0a48d27d6ff5535919a567d3fdd8f3d33e9c9f1b/research-notes/December-11-bounds.md).
* E. Glazer, [NF132 predecessor transfer, finite split, ordinary proof compiler](https://github.com/elliotglazer/busy-beaver/blob/0a48d27d6ff5535919a567d3fdd8f3d33e9c9f1b/research-notes/nf132-20261210/predecessor/transfer.md), and [conditional PA argument](https://github.com/elliotglazer/busy-beaver/blob/0a48d27d6ff5535919a567d3fdd8f3d33e9c9f1b/research-notes/nf132-20261210/PA-COROLLARY.md).
* E. Glazer, [Full Rosser Counting at 169 states](https://github.com/elliotglazer/busy-beaver/blob/691158c0bd59e13d687fecee531f5d23763fc2f4/research-notes/six-20261212/AxCount169/LOGIC.md).
* E. Glazer, [A 180-state ordinary Busy Beaver bound for NF+CS and the finite Mahlo scheme](https://github.com/elliotglazer/busy-beaver/blob/691158c0bd59e13d687fecee531f5d23763fc2f4/research-notes/six-20261212/CS180/proof.md).

The original releases and their authorship conventions are retained. The new paper argument uses AI assistance; earlier machine and interpretation contributions are acknowledged in the cited releases.
