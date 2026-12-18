import EndToEnd
import Literal138

/- State the result directly about the 276 explicit actions and the union
   of New Foundations with the singleton theory of Rosser Counting. -/
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 5000000
namespace AxCount138
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory NFCS.Binary

theorem checked :
    literal.states = 138 ∧ validRows literal = true ∧ haltEdges literal = 1 ∧
    (∀ q, q ≤ literal.states → Accessible literal q) ∧
    (Halts literal ⟨0,0,0⟩ ↔
       ((NewFoundations ∪ {FFL.FirstOrder.SetTheory.Axiom.counting} : SetTheory) ⊢
          (⊥ : Sentence ℒₛₑₜ))) := by
  rw [identical]
  exact CountingMachine.checked_machine

theorem consistency :
    (¬ Halts literal ⟨0,0,0⟩) ↔
      Entailment.Consistent (NewFoundations ∪ {FFL.FirstOrder.SetTheory.Axiom.counting} : SetTheory) := by
  rw [identical]
  exact CountingMachine.blank_nonhalting_iff_consistent

#check checked
#check consistency
#print axioms identical
#print axioms checked
#print axioms consistency
#print axioms CountingMachine.blank_halts_iff_counting_refutes
#print axioms CountingMachine.blank_nonhalting_iff_consistent
#print axioms CountingMachine.checked_machine
end AxCount138
