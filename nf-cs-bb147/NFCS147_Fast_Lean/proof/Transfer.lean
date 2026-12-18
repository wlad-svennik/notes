import Numerical
import Classic
import Equivalence

namespace NFCS
open Binary

/-- The 147-state binary machine searches the same refutation target
    as the original seven rows of the 149-state NF+CS construction. -/
theorem reduced_halts_iff_original :
    Halts compact ⟨0,0,0⟩ ↔ Original42.Generated 2 :=
  (same_halt.trans literal_program).trans Equivalence.generated_iff.symm

theorem reduced_checked :
    compact.states = 147 ∧ validRows compact = true ∧ haltEdges compact = 1 ∧
    (∀ q, q ≤ compact.states → Accessible compact q) ∧
    (Halts compact ⟨0,0,0⟩ ↔ Original42.Generated 2) :=
  ⟨Binary.count, Binary.valid, single_stop, all_accessible, reduced_halts_iff_original⟩

#print axioms Published.file_matches
#print axioms Equivalence.generated_iff
#print axioms reduced_halts_iff_original
#print axioms reduced_checked
end NFCS
