import RankConsistency
import EndToEnd

/-! Optional consequences of the upstream rank-scheme comparison.
For each external natural number n, the rank axiom asks for a hierarchy
of iterated power sets starting at ω, indexed through an ordinal θ that
admits no injection into the n-th iterated power set of ω.
See the definitions in MHRank and MHRankZ. -/
set_option autoImplicit false
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace CountingMachine
open NFCS.Binary

private theorem refutation_of_equi {S T : SetTheory}
    (eq : Entailment.Consistent S ↔ Entailment.Consistent T) :
    (S ⊢ (⊥ : Sentence ℒₛₑₜ)) ↔ (T ⊢ (⊥ : Sentence ℒₛₑₜ)) := by
  classical
  have q := Entailment.consistent_iff_unprovable_bot.symm.trans
    (eq.trans Entailment.consistent_iff_unprovable_bot)
  simpa only [Classical.not_not] using not_congr q

theorem blank_halts_iff_zr_refutes :
    Halts compact ⟨0,0,0⟩ ↔ (𝗭𝗥 ⊢ (⊥ : Sentence ℒₛₑₜ)) :=
  blank_halts_iff_counting_refutes.trans
    (refutation_of_equi consistent_nfc_iff_consistent_zr)

theorem blank_nonhalting_iff_consistent_zr :
    (¬ Halts compact ⟨0,0,0⟩) ↔ Entailment.Consistent 𝗭𝗥 :=
  blank_nonhalting_iff_consistent.trans consistent_nfc_iff_consistent_zr

theorem blank_halts_iff_zcr_refutes :
    Halts compact ⟨0,0,0⟩ ↔ (𝗭𝗖𝗥 ⊢ (⊥ : Sentence ℒₛₑₜ)) :=
  blank_halts_iff_counting_refutes.trans
    (refutation_of_equi consistent_nfc_iff_consistent_zcr)

theorem blank_nonhalting_iff_consistent_zcr :
    (¬ Halts compact ⟨0,0,0⟩) ↔ Entailment.Consistent 𝗭𝗖𝗥 :=
  blank_nonhalting_iff_consistent.trans consistent_nfc_iff_consistent_zcr

theorem blank_halts_iff_ztr_refutes :
    Halts compact ⟨0,0,0⟩ ↔ (𝗭𝗧𝗥 ⊢ (⊥ : Sentence ℒₛₑₜ)) :=
  blank_halts_iff_counting_refutes.trans
    (refutation_of_equi consistent_nfc_iff_consistent_ztr)

theorem blank_nonhalting_iff_consistent_ztr :
    (¬ Halts compact ⟨0,0,0⟩) ↔ Entailment.Consistent 𝗭𝗧𝗥 :=
  blank_nonhalting_iff_consistent.trans consistent_nfc_iff_consistent_ztr

theorem blank_halts_iff_mr_refutes :
    Halts compact ⟨0,0,0⟩ ↔ (𝗠𝗥 ⊢ (⊥ : Sentence ℒₛₑₜ)) :=
  blank_halts_iff_counting_refutes.trans
    (refutation_of_equi consistent_nfc_iff_consistent_mr)

theorem blank_nonhalting_iff_consistent_mr :
    (¬ Halts compact ⟨0,0,0⟩) ↔ Entailment.Consistent 𝗠𝗥 :=
  blank_nonhalting_iff_consistent.trans consistent_nfc_iff_consistent_mr

theorem blank_halts_iff_mhr_refutes :
    Halts compact ⟨0,0,0⟩ ↔ (𝗠𝗛𝗥 ⊢ (⊥ : Sentence ℒₛₑₜ)) :=
  blank_halts_iff_counting_refutes.trans
    (refutation_of_equi consistent_nfc_iff_consistent_mhr)

theorem blank_nonhalting_iff_consistent_mhr :
    (¬ Halts compact ⟨0,0,0⟩) ↔ Entailment.Consistent 𝗠𝗛𝗥 :=
  blank_nonhalting_iff_consistent.trans consistent_nfc_iff_consistent_mhr

#print axioms blank_halts_iff_zr_refutes
#print axioms blank_nonhalting_iff_consistent_zr
#print axioms blank_halts_iff_zcr_refutes
#print axioms blank_nonhalting_iff_consistent_zcr
#print axioms blank_halts_iff_ztr_refutes
#print axioms blank_nonhalting_iff_consistent_ztr
#print axioms blank_halts_iff_mr_refutes
#print axioms blank_nonhalting_iff_consistent_mr
#print axioms blank_halts_iff_mhr_refutes
#print axioms blank_nonhalting_iff_consistent_mhr
end CountingMachine
