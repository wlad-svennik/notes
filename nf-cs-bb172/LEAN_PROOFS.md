# End-to-end verification

[Full formalization and reproducible build](NF_CS_Full_Lean.zip). The principal declaration statements are also browsable as [FullNFCSAutonomous.lean](FullNFCSAutonomous.lean) and [FullNFCS166.lean](FullNFCS166.lean). In the source, 𝗡𝗙𝗔 denotes first-order NF plus the full Cantorian Sets sentence.

| Declaration in namespace NFCS | Initial condition |
| --- | --- |
| `blank172_halts_iff_nfcs_refutes` | Blank tape |
| `marked171_halts_iff_nfcs_refutes` | One mark at −1 |
| `ten166_halts_iff_nfcs_refutes` | Some diagonal input F(n), ten rows |
| `nine166_halts_iff_nfcs_refutes` | Some diagonal input F(n), nine rows |

The [axiom inventory](RELEASE_AXIOMS.txt) lists propositional extensionality, classical choice and quotient soundness for each. Checking these statements leaves the truth of consistency of NF+CS open. For a consistent theory, the autonomous machines run forever and all supplied inputs fail to halt.

In the autonomous proof, the blank startup reaches its first fresh census configuration after 213,191 physical steps. A fresh epoch copies the next natural number into the proof stream. The proof shows how a finite refuting word can be reached even when an earlier epoch leaves residual rank and cached data. The reverse implication proves that every accepting observation comes from derivability of code 3. The one-mark proof checks its own starting configuration and admission to this same argument.

[Standalone numerical machine proof](NF_CS_166_Proof.zip) provides the two 166-state recognizers through ground derivability using only Lean's standard distribution. [Physical verification package](NF_CS_Machine_Lean.zip) retains the earlier component checks, including the literal-table parser, first Cantor field reader, signed register interfaces, comparator and observer, input-zero recurrences and bounded window traversal certificates. Their historical readmes describe the state of verification at the time of each package. The full project above joins these layers.

The [earlier 204-state result](Historical204.lean) is also complete as a Lean theorem. Its proof additionally trusts twelve compiled native_decide reductions. The archive includes its separate axiom report at receipts/historical204-axioms.txt inside NF_CS_Full_Lean.zip.

The full source package includes the checked NF+CS interpretations and the exact record of its one import-only optimization. The original and optimized Jensen modules were compared declaration by declaration.
