import Numerical
import Quant158
namespace Z158
open NFCS.Binary
theorem refutation_of_halts (h : Halts compact ⟨0,0,0⟩) : Second.Refuted := by
  apply Classical.byContradiction
  intro n
  obtain ⟨m⟩ := Second.countable_of_con n
  exact m.no_two (table_checked.2.2.2.2.mp h)

#print axioms refutation_of_halts
end Z158
