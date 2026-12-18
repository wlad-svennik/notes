import Transfer
import Standard
import Audit147
import File147

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
namespace NFCS
open Binary
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

def sourceText : String := include_str "machine.tm"

theorem exact_nfcs_target : 𝗡𝗙𝗔 = 𝗡𝗙 ∪ ({Axiom.cantorianSets} : SetTheory) := rfl
#print axioms exact_nfcs_target

/-- The earlier 147-state machine for NF plus full Cantorian Sets.
    Accessibility refers to paths in the transition graph. -/
theorem earlier147_checked :
    Binary.render compact = sourceText ∧
    compact.states = 147 ∧ validRows compact = true ∧ haltEdges compact = 1 ∧
    (∀ q, q ≤ compact.states → Accessible compact q) ∧
    compact.fetch 44 0 = ⟨false, .left, 147⟩ ∧
    (∀ k, k ≤ 431118 → (run compact k ⟨0,0,0⟩).q ≠ compact.states) ∧
    (Halts compact ⟨0,0,0⟩ ↔ (𝗡𝗙𝗔 ⊢ (⊥ : Sentence ℒₛₑₜ))) ∧
    ((¬ Halts compact ⟨0,0,0⟩) ↔ Entailment.Consistent 𝗡𝗙𝗔) :=
  ⟨render_exact, Binary.count, Binary.valid, single_stop, all_accessible, only_stop.2, no_early_stop,
   compact_halts_iff_nfcs_refutes, compact_nonhalting_iff_consistent_nfcs⟩

#check earlier147_checked
#print axioms earlier147_checked
end NFCS
