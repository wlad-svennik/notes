# What the machine verification proves

Ten of the twelve release theorems express machine halting as first-order refutability in NF plus full Cantorian Sets. Two further theorems identify what the blank-tape machine decides about the finite Mahlo scheme. For the supplied-input machines the existential quantifier ranges over all natural numbers. The [release module](NFCSRelease.lean) parses the literal machine files in the theorem statements. Its [axiom inventory](RELEASE_AXIOMS.txt) lists the standard three Lean axioms for all twelve declarations.

| Declaration in NFCS.Release | Starting configuration or input family | Underlying proof |
| --- | --- | --- |
| blank172 | All cells zero | [Autonomous proof](FullNFCSAutonomous.lean) |
| marked171 | Single mark at −1 | [Autonomous proof](FullNFCSAutonomous.lean) |
| onHead171 | Single mark directly under the head | [One-mark coupling](OnHead171FirstOrder.lean) |
| threeMarks171 | Marks at −3, −2 and −1, stock ten-row program | [Three-mark coupling](ThreeMarkComparison.lean) |
| ten167 | Fixed right exterior, ten-row calculus | [Ten-row proof](FixedTen167FirstOrder.lean) |
| nine167 | Fixed right exterior, nine-row calculus | [Nine-row proof](FixedNine167FirstOrder.lean) |
| ten166 and nine166 | Proof number n with n return blocks | [Both supplied-input proofs](FullNFCS166.lean) |
| ten166_compact and nine166_compact | Proof number n with the compact block budget K(n) | [Both compact proofs](NFCSCompactCalibration.lean) |

The blank startup reaches its first fresh census configuration after 213,191 individual tape steps. A fresh epoch copies the next natural number into the proof stream. The formal argument shows that a finite refuting word will eventually be reached even when an earlier epoch leaves residual data. The reverse implication shows that every accepting observation comes from a derivation of formula code 3. The one-mark theorem verifies its own starting configuration and admission to the census.

For the on-head variant the first move brings the sole mark to the left of the head. A tape invariant then couples the two one-mark machines, including their one exceptional transition. For the stock three-mark variant the first three steps of the blank machine write the exact prepared tape. The proof checks the two subsequent runs and shows that the blank machine's extra step on the accepting branch reaches the designated halt.

The [two Mahlo theorems](NFCSMahlo.lean) are blank172_nonhalting_iff_consistent_zfcm and blank172_halts_iff_zfcm_refutes. The first identifies an infinite run with the consistency of the specified first-order ZFC extension. The second identifies a finite halting run with a derivation of falsum in that theory. Both use the companion's full equiconsistency theorem.

The 167-state proofs check both fixed-exterior programs through their decoder, register operations, comparator, command semantics and separate axiom emitters. The ten-row emitter counts rank upward. The nine-row one uses a different sequence of rows. Each existential acceptance theorem holds with the fixed exterior even for arbitrarily large unary inputs.

The [166-state pointwise proof](ProofInput166.lean) works for every proof number and every block budget, including zero. The compact generator supplies its k-th additional block when the number reaches the k-th threshold. From a threshold t, the next is computed by applying x ↦ x(x+3)/2 twice, starting at t=1. If at least k+1 blocks are present, then 5^(2^k) ≤ n. A refuting command transcript has an unused tail, which the proof can pad enough to cross any fixed block threshold. This establishes the existential result for both tables.

The [complete source distribution](NF_CS_Full_Lean.zip) includes the physical certificates and the first-order interpretation. The [standalone numerical distribution](NF_CS_166_Proof.zip) rebuilds with the Lean standard distribution. The [earlier component package](NF_CS_Machine_Lean.zip) preserves the first table, field-reader and interface checks.

The [historical 204-state theorem](Historical204.lean) is also an equivalence on blank tape. Its inherited proof uses twelve native_decide reductions in addition to the three standard axioms. The full source package includes its separate inventory in receipts/historical204-axioms.txt.
