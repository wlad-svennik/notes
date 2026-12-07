import Fixed167Calibration
import Fixed167RawCalibration

namespace NFCS.Fixed167
open FFL FFL.FirstOrder

/-- The literal nine-row, 167-working-state table with a fixed right exterior
accepts at least one supplied natural-number input exactly when NF with the
full Axiom of Cantorian Sets has a first-order proof of falsehood. -/
theorem nine167_halts_iff_nfa :
    (∃ n, Binary.Halts Binary.nine167 (input n)) ↔ (𝗡𝗙𝗔 ⊢ (⊥ : Sentence ℒₛₑₜ)) := by
  calc
    (∃ n, Binary.Halts Binary.nine167 (input n)) ↔ ∃ n, Accept .ranked 8 (inputRegisters n) :=
      exists_congr fun n => nine167_halts_iff_source n
    _ ↔ (𝗡𝗙𝗔 ⊢ (⊥ : Sentence ℒₛₑₜ)) := ranked_nine_source_iff_nfa

#print axioms nine167_halts_iff_nfa
end NFCS.Fixed167
