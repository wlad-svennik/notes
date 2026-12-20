import Verified143
import NFUIAConsistent
import FiniteLevels146

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory NFCS NFCS.Binary NFCS.FiniteMahlo
namespace Fiber
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

theorem nonhalting_iff_consistent_zfcm :
    (¬Halts compact ⟨0,0,0⟩) ↔ Entailment.Consistent 𝗭𝗙𝗖𝗠 :=
  nonhalting_iff_consistent_nfcs.trans consistent_nfa_iff_consistent_zfcm

theorem halt_iff_zfcm_refutation :
    Halts compact ⟨0,0,0⟩ ↔ (𝗭𝗙𝗖𝗠 ⊢ (⊥ : Sentence ℒₛₑₜ)) := by
  have h := (not_congr nonhalting_iff_consistent_zfcm).trans
    (Entailment.not_consistent_iff_inconsistent.trans Entailment.inconsistent_iff_provable_bot)
  simpa only [Classical.not_not] using h

theorem nonhalting_iff_all_mahlo_levels :
    (¬Halts compact ⟨0,0,0⟩) ↔ ∀ n : ℕ, Entailment.Consistent (level n) :=
  nonhalting_iff_consistent_zfcm.trans FiniteMahlo.consistent_iff

theorem halts_iff_some_mahlo_level :
    Halts compact ⟨0,0,0⟩ ↔ ∃ n : ℕ, level n ⊢ (⊥ : Sentence ℒₛₑₜ) :=
  halt_iff_zfcm_refutation.trans (FiniteMahlo.provable_iff ⊥)

/-- The scheme is indexed by external natural numbers. The existential
quantifier belongs on the refutation side of the equivalence. -/
theorem verified143 :
    render compact = (include_str "machine.tm") ∧
    compact.states = 143 ∧ validRows compact = true ∧ haltEdges compact = 1 ∧
    (∀ q, q ≤ compact.states → Accessible compact q) ∧
    (Halts compact ⟨0,0,0⟩ ↔ (𝗡𝗙𝗔 ⊢ (⊥ : Sentence ℒₛₑₜ))) ∧
    ((¬Halts compact ⟨0,0,0⟩) ↔ Entailment.Consistent 𝗡𝗙𝗔) ∧
    (Halts compact ⟨0,0,0⟩ ↔ (𝗭𝗙𝗖𝗠 ⊢ (⊥ : Sentence ℒₛₑₜ))) ∧
    (Halts compact ⟨0,0,0⟩ ↔ ∃ n : ℕ, level n ⊢ (⊥ : Sentence ℒₛₑₜ)) ∧
    ((¬Halts compact ⟨0,0,0⟩) ↔ ∀ n : ℕ, Entailment.Consistent (level n)) :=
  ⟨render_exact,checked_nfcs.1,checked_nfcs.2.1,checked_nfcs.2.2.1,checked_nfcs.2.2.2.1,
   halt_iff_nfcs_refutation,nonhalting_iff_consistent_nfcs,halt_iff_zfcm_refutation,
   halts_iff_some_mahlo_level,nonhalting_iff_all_mahlo_levels⟩

#check halt_iff_nfcs_refutation
#check halt_iff_zfcm_refutation
#check halts_iff_some_mahlo_level
#check nonhalting_iff_all_mahlo_levels
#print axioms halt_iff_zfcm_refutation
#print axioms nonhalting_iff_consistent_zfcm
#print axioms Published.file_matches
#print axioms NFCS.Binary.render_exact
#print axioms CountingMachine.table_checked
#print axioms nonhalting_implies_consistent_nfcs
#print axioms injection_nf_of_consistent_nfcs
#print axioms CompactCS.surjection_of_injection
#print axioms nonhalting_of_consistent_nfcs
#print axioms nonhalting_iff_consistent_nfcs
#print axioms halt_iff_nfcs_refutation
#print axioms published_halts_iff_nfcs
#print axioms has_model_iff_consistent_nfcs
#print axioms checked_nfcs
#print axioms consistent_nfa_iff_consistent_zfcm
#print axioms FiniteMahlo.provable_iff
#print axioms halts_iff_some_mahlo_level
#print axioms nonhalting_iff_all_mahlo_levels
#print axioms verified143
end Fiber
