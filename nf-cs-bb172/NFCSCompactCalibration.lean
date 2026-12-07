import NFCSCompactInput
import NFCSCurrentEquivalence

open FFL FFL.FirstOrder
namespace NFCS.Compact
open Binary

theorem ten166_compact_halts_iff_nfcs_refutes :
    (∃ n, Halts ten166 (proofInput n (blocks n))) ↔ (𝗡𝗙𝗔 ⊢ (⊥ : Sentence ℒₛₑₜ)) :=
  ten166_compact_iff_ground.trans stock_positive_ground_goal_iff_nfa

theorem nine166_compact_halts_iff_nfcs_refutes :
    (∃ n, Halts nine166 (proofInput n (blocks n))) ↔ (𝗡𝗙𝗔 ⊢ (⊥ : Sentence ℒₛₑₜ)) :=
  nine166_compact_iff_ground.trans current_ground_goal_iff_nfa

#print axioms ten166_compact_halts_iff_nfcs_refutes
#print axioms nine166_compact_halts_iff_nfcs_refutes
end NFCS.Compact
