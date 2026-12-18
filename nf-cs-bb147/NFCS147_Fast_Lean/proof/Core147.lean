import Transfer
import File147
import Audit147

namespace NFCS
open Binary
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

def literalText : String := include_str "machine.tm"

/-- A direct statement about the literal machine and the original calculus,
    independent of the first-order interpretation and Mathlib. -/
theorem core147_checked :
    Binary.render compact = literalText ∧
    compact.states = 147 ∧ validRows compact = true ∧ haltEdges compact = 1 ∧
    (∀ q, q ≤ compact.states → Accessible compact q) ∧
    compact.fetch 44 0 = ⟨false, .left, 147⟩ ∧
    (∀ k, k ≤ 429674 → (run compact k ⟨0,0,0⟩).q ≠ compact.states) ∧
    (Halts compact ⟨0,0,0⟩ ↔ Original42.Generated 2) :=
  ⟨render_exact, Binary.count, Binary.valid, single_stop, all_accessible, only_stop.2,
    no_early_stop, reduced_halts_iff_original⟩

#check core147_checked
#print axioms Binary.render_exact
#print axioms core147_checked
end NFCS
