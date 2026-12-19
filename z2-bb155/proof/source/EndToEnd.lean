import Backward
import Quant155

/- The equivalence and its two separate reductions. This file does
   not import the standard-model corollary. -/
namespace Z155
open NFCS.Binary

theorem refutation_of_halts (h : Halts compact ⟨0,0,0⟩) : Second.Refuted := by
  apply Classical.byContradiction
  intro n
  obtain ⟨m⟩ := Second.countable_of_con n
  exact m.no_two (table_checked.2.2.2.2.mp h)

theorem halts_iff_refuted : Halts compact ⟨0,0,0⟩ ↔ Second.Refuted :=
  ⟨refutation_of_halts,halts_of_refutation⟩

theorem checked_machine :
    compact.states = 155 ∧ validRows compact = true ∧ haltEdges compact = 1 ∧
    (∀ q, q ≤ compact.states → Accessible compact q) ∧
    (Halts compact ⟨0,0,0⟩ ↔ Second.Refuted) :=
  ⟨table_checked.1,table_checked.2.1,table_checked.2.2.1,
    table_checked.2.2.2.1,halts_iff_refuted⟩

theorem nonhalting_iff_consistent :
    (¬Halts compact ⟨0,0,0⟩) ↔ ¬Second.Refuted := not_congr halts_iff_refuted

theorem nonhalting_iff_model :
    (¬Halts compact ⟨0,0,0⟩) ↔ ∃ m : Second.Structure, m.Z2 :=
  nonhalting_iff_consistent.trans Second.completeness

#print axioms refutation_of_halts
#print axioms halts_of_refutation
#print axioms checked_machine
#print axioms nonhalting_iff_model
end Z155
