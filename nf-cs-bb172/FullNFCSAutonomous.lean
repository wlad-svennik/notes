import AutonomousRawCalibration
import CensusCommands
import NFCSCurrentEquivalence
import LiteralTableFiles

open FFL FFL.FirstOrder
namespace NFCS
open Binary Autonomous

/-- The published two-symbol 172-working-state machine, started on an entirely blank tape. -/
theorem blank172_halts_iff_nfcs_refutes :
    Halts blank172 ⟨0,0,0⟩ ↔ (𝗡𝗙𝗔 ⊢ (⊥ : Sentence ℒₛₑₜ)) :=
  blank172_halts_iff_census.trans (blank_admission_iff.trans stock_positive_ground_goal_iff_nfa)

/-- The published 171-working-state machine, started with its head on zero and its sole mark at minus one. -/
theorem marked171_halts_iff_nfcs_refutes :
    Halts marked171 ⟨0,1,0⟩ ↔ (𝗡𝗙𝗔 ⊢ (⊥ : Sentence ℒₛₑₜ)) :=
  marked171_halts_iff_census.trans (marked_admission_iff.trans stock_positive_ground_goal_iff_nfa)

#print axioms blank172_halts_iff_nfcs_refutes
#print axioms marked171_halts_iff_nfcs_refutes
end NFCS
