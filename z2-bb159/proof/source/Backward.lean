import Numerical
import Lower
import Complete159

namespace Z159
open NFCS.Binary
theorem model_of_nonhalting (h : ¬ Halts compact ⟨0,0,0⟩) :
    ∃ m : Second.Structure, m.Z2 :=
  model_of_nonhalting_rules (fun p => h (table_checked.2.2.2.2.mpr p))

theorem halts_of_refutation (h : Second.Refuted) : Halts compact ⟨0,0,0⟩ :=
  Classical.byContradiction fun n => Second.completeness.mpr (model_of_nonhalting n) h

#print axioms halts_of_refutation
end Z159
