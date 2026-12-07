import FullNFCSAutonomous
import NFUIAConsistent

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
namespace NFCS
open Binary

/-- From the literal blank tape to the consistency of ZFC plus one
existence sentence for each external finite Mahlo level. -/
theorem blank172_nonhalting_iff_consistent_zfcm :
    ¬Halts blank172 ⟨0,0,0⟩ ↔ Entailment.Consistent 𝗭𝗙𝗖𝗠 :=
  (not_congr blank172_halts_iff_nfcs_refutes).trans
    (Entailment.consistent_iff_unprovable_bot.symm.trans consistent_nfa_iff_consistent_zfcm)

/-- The corresponding positive statement identifies a finite halting computation
with the existence of a formal refutation in ZFC with the finite Mahlo scheme. -/
theorem blank172_halts_iff_zfcm_refutes :
    Halts blank172 ⟨0,0,0⟩ ↔ (𝗭𝗙𝗖𝗠 ⊢ (⊥ : Sentence ℒₛₑₜ)) := by
  classical
  have q := (not_congr blank172_nonhalting_iff_consistent_zfcm).trans
    (Entailment.not_consistent_iff_inconsistent.trans Entailment.inconsistent_iff_provable_bot)
  simpa only [Classical.not_not] using q

#print axioms blank172_nonhalting_iff_consistent_zfcm
#print axioms blank172_halts_iff_zfcm_refutes
end NFCS
