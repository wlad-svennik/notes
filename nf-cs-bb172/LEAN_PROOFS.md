# What the machine verification proves

Every theorem below is an equivalence with the first-order assertion that NF plus full Cantorian Sets derives falsum. For the supplied-input machines the existential quantifier ranges over all natural numbers. The [release module](NFCSRelease.lean) parses the literal machine files in the theorem statements. Its [axiom inventory](RELEASE_AXIOMS.txt) lists the standard three Lean axioms for all eight declarations.

| Declaration in NFCS.Release | Starting configuration or input family | Underlying proof |
| --- | --- | --- |
| blank172 | All cells zero | [Autonomous proof](FullNFCSAutonomous.lean) |
| marked171 | Single mark at −1 | [Autonomous proof](FullNFCSAutonomous.lean) |
| ten167 | Fixed right exterior, ten-row calculus | [Ten-row proof](FixedTen167FirstOrder.lean) |
| nine167 | Fixed right exterior, nine-row calculus | [Nine-row proof](FixedNine167FirstOrder.lean) |
| ten166 and nine166 | Proof number n with n return blocks | [Both supplied-input proofs](FullNFCS166.lean) |
| ten166_compact and nine166_compact | Proof number n with the compact block budget K(n) | [Both compact proofs](NFCSCompactCalibration.lean) |

The blank startup reaches its first fresh census configuration after 213,191 individual tape steps. A fresh epoch copies the next natural number into the proof stream. The formal argument shows that a finite refuting word will eventually be reached even when an earlier epoch leaves residual data. The reverse implication shows that every accepting observation comes from a derivation of formula code 3. The one-mark theorem verifies its own starting configuration and admission to the census.

The 167-state proofs check both fixed-exterior programs through their decoder, register operations, comparator, command semantics and separate axiom emitters. The ten-row emitter counts rank upward. The nine-row one uses a different sequence of rows. Each existential acceptance theorem holds with the fixed exterior even for arbitrarily large unary inputs.

The [166-state pointwise proof](ProofInput166.lean) works for every proof number and every block budget, including zero. The compact generator supplies its k-th additional block when the number reaches the k-th threshold. From a threshold t, the next is computed by applying x ↦ x(x+3)/2 twice, starting at t=1. If at least k+1 blocks are present, then 5^(2^k) ≤ n. A refuting command transcript has an unused tail, which the proof can pad enough to cross any fixed block threshold. This establishes the existential result for both tables.

The [complete source distribution](NF_CS_Full_Lean.zip) includes the physical certificates and the first-order interpretation. The [standalone numerical distribution](NF_CS_166_Proof.zip) rebuilds with the Lean standard distribution. The [earlier component package](NF_CS_Machine_Lean.zip) preserves the first table, field-reader and interface checks.

The [historical 204-state theorem](Historical204.lean) is also an equivalence on blank tape. Its inherited proof uses twelve native_decide reductions in addition to the three standard axioms. The full source package includes its separate inventory in receipts/historical204-axioms.txt.
