import OnHead171
import FullNFCSAutonomous
namespace NFCS
open FFL FFL.FirstOrder Binary

/-- Exactly one marked cell, directly under the initial head, and otherwise blank. -/
theorem onHead171_halts_iff_nfcs_refutes : Halts onHead171 ⟨0,0,1⟩ ↔ (𝗡𝗙𝗔 ⊢ (⊥ : Sentence ℒₛₑₜ)) :=
  onHead171_halts_iff_marked171.trans marked171_halts_iff_nfcs_refutes

#print axioms onHead171_halts_iff_nfcs_refutes
end NFCS
