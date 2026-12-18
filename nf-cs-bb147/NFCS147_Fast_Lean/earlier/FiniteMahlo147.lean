import Earlier147
import EndToEnd
import FiniteLevels147

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
namespace NFCS
open Binary FiniteMahlo

/-- Transport the exact NF+CS consistency criterion through both directions
    of equiconsistency and then use finite proof support. -/
theorem nonhalting_iff_all_mahlo_levels :
    (¬ Halts compact ⟨0,0,0⟩) ↔ ∀ n : ℕ, Entailment.Consistent (level n) :=
  compact_nonhalting_iff_consistent_nfcs.trans
    (consistent_nfa_iff_consistent_zfcm.trans FiniteMahlo.consistent_iff)

/-- A single finite level suffices to witness a refutation. -/
theorem halts_iff_some_mahlo_level :
    Halts compact ⟨0,0,0⟩ ↔ ∃ n : ℕ, level n ⊢ (⊥ : Sentence ℒₛₑₜ) :=
  compact_halts_iff_zfcm_refutes.trans (FiniteMahlo.provable_iff ⊥)

/-- The quantifier on n is inside the right side of the equivalence. -/
theorem earlier147_finite_mahlo :
    Binary.render compact = sourceText ∧
    compact.states = 147 ∧ validRows compact = true ∧ haltEdges compact = 1 ∧
    (Halts compact ⟨0,0,0⟩ ↔ (𝗡𝗙𝗔 ⊢ (⊥ : Sentence ℒₛₑₜ))) ∧
    (Halts compact ⟨0,0,0⟩ ↔ (𝗭𝗙𝗖𝗠 ⊢ (⊥ : Sentence ℒₛₑₜ))) ∧
    ((¬ Halts compact ⟨0,0,0⟩) ↔ Entailment.Consistent 𝗭𝗙𝗖𝗠) ∧
    (Halts compact ⟨0,0,0⟩ ↔ ∃ n : ℕ, level n ⊢ (⊥ : Sentence ℒₛₑₜ)) ∧
    ((¬ Halts compact ⟨0,0,0⟩) ↔ ∀ n : ℕ, Entailment.Consistent (level n)) :=
  ⟨render_exact, Binary.count, Binary.valid, single_stop,
    compact_halts_iff_nfcs_refutes, compact_halts_iff_zfcm_refutes,
    compact_nonhalting_iff_consistent_zfcm, halts_iff_some_mahlo_level,
    nonhalting_iff_all_mahlo_levels⟩

#check consistent_nfa_iff_consistent_zfcm
#check earlier147_finite_mahlo
#print axioms Binary.render_exact
#print axioms consistent_zfcm_of_consistent_nfa
#print axioms consistent_nfuia_of_consistent_zfcm
#print axioms consistent_nfa_of_consistent_nfuia
#print axioms consistent_nfa_iff_consistent_zfcm
#print axioms nonhalting_iff_all_mahlo_levels
#print axioms halts_iff_some_mahlo_level
#print axioms earlier147_finite_mahlo
end NFCS
