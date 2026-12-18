import NFCSLower146
import Interpretation
import Preimage146
import InjectionTower146

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory NFCS.Binary
namespace Fiber
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

theorem nonhalting_of_consistent_nfcs (h : Entailment.Consistent 𝗡𝗙𝗔) :
    ¬Halts compact ⟨0,0,0⟩ := by
  obtain ⟨V,s,ne,hNF,inj⟩ := injection_nf_of_consistent_nfcs h
  exact nonhalting_of_surjection (V := V) (CompactCS.surjection_of_injection inj)

theorem nonhalting_iff_consistent_nfcs :
    (¬Halts compact ⟨0,0,0⟩) ↔ Entailment.Consistent 𝗡𝗙𝗔 :=
  ⟨nonhalting_implies_consistent_nfcs,nonhalting_of_consistent_nfcs⟩

theorem halt_iff_nfcs_refutation :
    Halts compact ⟨0,0,0⟩ ↔ (𝗡𝗙𝗔 ⊢ (⊥ : Sentence ℒₛₑₜ)) := by
  refine ⟨fun h => Classical.byContradiction fun hn => ?_, nfcs_refutation_implies_halt⟩
  exact nonhalting_of_consistent_nfcs (Entailment.consistent_iff_unprovable_bot.mpr hn) h

theorem has_model_iff_consistent_nfcs : HasModel ↔ Entailment.Consistent 𝗡𝗙𝗔 :=
  nonhalting_iff_model.symm.trans nonhalting_iff_consistent_nfcs

theorem published_halts_iff_nfcs :
    Published.Halts Published.machine ↔ (𝗡𝗙𝗔 ⊢ (⊥ : Sentence ℒₛₑₜ)) :=
  same_halt.symm.trans halt_iff_nfcs_refutation

theorem checked_nfcs :
    compact.states = 146 ∧ validRows compact = true ∧ haltEdges compact = 1 ∧
    (∀ q, q ≤ compact.states → Accessible compact q) ∧
    (Halts compact ⟨0,0,0⟩ ↔ (𝗡𝗙𝗔 ⊢ (⊥ : Sentence ℒₛₑₜ))) :=
  ⟨checked_machine.1, checked_machine.2.1, checked_machine.2.2.1,
    checked_machine.2.2.2.1, halt_iff_nfcs_refutation⟩

#print axioms Published.file_matches
#print axioms NFCS.Binary.render_exact
#print axioms CountingMachine.table_checked
#print axioms checked_machine
#print axioms interpretation
#print axioms injection_model
#print axioms nonhalting_implies_consistent_nfcs
#print axioms injection_nf_of_consistent_nfcs
#print axioms CompactCS.surjection_of_injection
#print axioms nonhalting_of_consistent_nfcs
#print axioms nonhalting_iff_consistent_nfcs
#print axioms halt_iff_nfcs_refutation
#print axioms published_halts_iff_nfcs
#print axioms has_model_iff_consistent_nfcs
#print axioms checked_nfcs
end Fiber
