import AscendingCalibration
import Fixed167RawCalibration
import NFCSCurrentEquivalence

namespace NFCS.Fixed167
open FFL FFL.FirstOrder

/-- The literal ten-row, ascending rank-counted 167-state table with its fixed
right exterior accepts a supplied natural exactly when some first-order NF+CS
refutation exists, with the existential quantifier over all supplied inputs. -/
theorem ten167_halts_iff_nfa :
    (∃ n, Binary.Halts Binary.ten167 (input n)) ↔ (𝗡𝗙𝗔 ⊢ (⊥ : Sentence ℒₛₑₜ)) := by
  calc
    (∃ n, Binary.Halts Binary.ten167 (input n)) ↔ ∃ n, AcceptFor rankedTenCut 3397 3411 8 (inputRegisters n) :=
      exists_congr fun n => ten167_halts_iff_source n
    _ ↔ Literal.Derivable Literal.ten 3 := rankedTen_supplied_iff_ground
    _ ↔ (𝗡𝗙𝗔 ⊢ (⊥ : Sentence ℒₛₑₜ)) := NFCS.current_ground_goal_iff_nfa

#print axioms ten167_halts_iff_nfa
end NFCS.Fixed167
