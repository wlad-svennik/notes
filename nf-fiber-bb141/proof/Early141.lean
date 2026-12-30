import Numerical141
import Serialize
import FiberModel
import PackReader

/-! The table check, the transfer of the calculus criterion, and the two
model constructions below run on the Lean distribution alone. The
first-order identification of the criterion is in Verified141. -/
open NFCS.Binary
namespace Fiber
set_option autoImplicit false

theorem halt_iff_generated141 :
    Halts compact ⟨0,0,0⟩ ↔ Gate42.Generated 2 :=
  same_halt.trans CountingMachine141.literal_program

theorem nonhalt_of_reader_model {V : Type} (m : Packed V) :
    ¬ Halts compact ⟨0,0,0⟩ :=
  fun h => upper m (halt_iff_generated141.mp h)

theorem system_of_nonhalt (h : ¬ Halts compact ⟨0,0,0⟩) :
    ∃ V : Type, Nonempty (System V) :=
  model (fun p => h (halt_iff_generated141.mpr p))

/-- This implication isolates the single theorem needed from the
first-order library. Neither the trigger nor its proof needs to inspect
the file or any machine-specific definitions. -/
theorem transfer141 {P : Prop} (trigger : Gate42.Generated 2 ↔ P) :
    render compact = (include_str "machine.tm") ∧
    compact.states = 141 ∧ validRows compact = true ∧ haltEdges compact = 1 ∧
    (∀ q, q ≤ compact.states → Accessible compact q) ∧
    (Halts compact ⟨0,0,0⟩ ↔ P) ∧
    ((¬ Halts compact ⟨0,0,0⟩) ↔ ¬ P) := by
  have h := halt_iff_generated141.trans trigger
  exact ⟨render_exact, NFCS.Binary.count, NFCS.Binary.valid, single_stop, all_accessible, h, not_congr h⟩

theorem early141 :
    render compact = (include_str "machine.tm") ∧
    compact.states = 141 ∧ validRows compact = true ∧ haltEdges compact = 1 ∧
    (∀ q, q ≤ compact.states → Accessible compact q) ∧
    (Halts compact ⟨0,0,0⟩ ↔ Gate42.Generated 2) ∧
    ((¬ Halts compact ⟨0,0,0⟩) ↔ ¬ Gate42.Generated 2) :=
  transfer141 Iff.rfl

#print axioms CountingMachine141.literal_program
#print axioms NFCS.Binary.render_exact
#print axioms CompactCS.packReader
#print axioms nonhalt_of_reader_model
#print axioms system_of_nonhalt
#print axioms transfer141
#print axioms early141
end Fiber

