import FullH
import NFUIAConsistent

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
namespace CompactCS

theorem blank_nonhalting_iff_consistent_zfcm :
    (¬ Published.Halts Published.machine) ↔ Entailment.Consistent 𝗭𝗙𝗖𝗠 :=
  (not_congr blank_halts_iff_nfcs_refutes).trans
    (Entailment.consistent_iff_unprovable_bot.symm.trans consistent_nfa_iff_consistent_zfcm)

theorem blank_halts_iff_zfcm_refutes :
    Published.Halts Published.machine ↔ (𝗭𝗙𝗖𝗠 ⊢ (⊥ : Sentence ℒₛₑₜ)) := by
  classical
  have q := (not_congr blank_nonhalting_iff_consistent_zfcm).trans
    (Entailment.not_consistent_iff_inconsistent.trans Entailment.inconsistent_iff_provable_bot)
  simpa only [Classical.not_not] using q

#print axioms blank_nonhalting_iff_consistent_zfcm
#print axioms blank_halts_iff_zfcm_refutes
end CompactCS
