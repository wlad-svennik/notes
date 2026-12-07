import ProofInput166
import NFCSCurrentEquivalence

open FFL FFL.FirstOrder
namespace NFCS
open Binary

/-- The stock ten-row binary table recognizes refutability of full NF + CS on the released finite-input convention. -/
theorem ten166_halts_iff_nfcs_refutes :
    (∃ n, Halts ten166 (proofInput n n)) ↔ (𝗡𝗙𝗔 ⊢ (⊥ : Sentence ℒₛₑₜ)) :=
  ten166_halts_iff_ground.trans stock_positive_ground_goal_iff_nfa

/-- The distinct nine-row countdown table recognizes the same first-order refutations. -/
theorem nine166_halts_iff_nfcs_refutes :
    (∃ n, Halts nine166 (proofInput n n)) ↔ (𝗡𝗙𝗔 ⊢ (⊥ : Sentence ℒₛₑₜ)) :=
  nine166_halts_iff_ground.trans current_ground_goal_iff_nfa

#print axioms ten166_halts_iff_nfcs_refutes
#print axioms nine166_halts_iff_nfcs_refutes
end NFCS
