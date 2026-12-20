import Numerical
import Serialize
import FiberModel
import PackReader

/-! A Mathlib-free check of the table, both simulation directions, and the
one-reader calculus. The first-order equivalence is in Verified143. -/
open NFCS.Binary
namespace Fiber

theorem nonhalt_of_reader_model {V : Type} (m : Packed V) :
    ¬ Halts compact ⟨0,0,0⟩ :=
  fun h => upper m (CountingMachine.table_checked.2.2.2.2.mp h)

theorem system_of_nonhalt (h : ¬ Halts compact ⟨0,0,0⟩) :
    ∃ V : Type, Nonempty (System V) :=
  model (fun p => h (CountingMachine.table_checked.2.2.2.2.mpr p))

#print axioms CountingMachine.table_checked
#print axioms NFCS.Binary.render_exact
#print axioms CompactCS.packReader
#print axioms nonhalt_of_reader_model
#print axioms system_of_nonhalt
end Fiber
