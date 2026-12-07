# Set theory in the companion formalization

The original nf-interp upload contains a 203-page mathematical companion and 216 project Lean sources also present in its standalone source tree. Its developments include plain New Foundations, Rosser's Axiom of Counting, and the full Axiom of Cantorian Sets. In the machine theorems 𝗡𝗙𝗔 designates first-order NF with full Cantorian Sets.

| Development | Lean theorem or target | Statement |
| --- | --- | --- |
| Plain NF | NFConsistentViaNFU · consistent_nf_of_jensen | Lean's metatheory proves the consistency of the encoded first-order NF theory via the Jensen/NFU construction. |
| NF plus full Counting | RankConsistency · consistent_nfc_iff_consistent_zcr | NF plus Counting is equiconsistent with Zermelo set theory with Choice and the specified rank axioms. |
| Full Cantorian Sets implies Counting | NFUCantor · HinU.counting_of_cantorianSets | A model of NFU with Infinity satisfying the full Cantorian Sets axiom satisfies Counting. |
| NF plus full Cantorian Sets | NFUIAConsistent · consistent_nfa_iff_consistent_zfcm | NF plus full Cantorian Sets is equiconsistent with ZFC together with a separate existence axiom for an n-Mahlo cardinal for each external finite n. |

The last theory is a first-order scheme indexed by the ordinary natural numbers. The same development shows that NF plus full Cantorian Sets and NFU plus Infinity plus full Cantorian Sets are equiconsistent. The full source archive contains the definitions, proofs and a replay target for each family. In the extracted project run, for example, `bash verify.sh RankConsistency 2` or `bash verify.sh NFUIAConsistent 2`. [Full source](NF_CS_Full_Lean.zip)

For three benchmark exports, an independent kernel accepted 15,463 declarations for plain NF consistency, 16,256 for NF plus Counting versus the rank theory, and 5,223 for Cantorian Sets implying Counting. Those counts include each theorem's transitive dependencies. The checker permitted only propositional extensionality, classical choice and quotient soundness. Its outputs are under receipts/ in the full source archive.

The replay trims a single umbrella import from NFUJensenModel.lean. The original module also elaborated under the pinned toolchain. Its 212 declaration names, types and universe parameters match the trimmed version. One opaque proof chooses a different existing ordered-ring instance for the integers. The archive contains the original file and the detailed comparison.
