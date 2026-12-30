import Adapter
import EndToEnd

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open NFFn NFFn.NF188Finite
open OpenTuring.Machine.Packed OpenTuring.PartialRun
open TenMachines TenMachines.Bridge

namespace Ax134
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem agrees : Agrees NFCS.Binary.compact machine := by
  exact ⟨rfl, by decide +kernel⟩

theorem verified :
    Exact machine 134 (include_str "Ax134.tm") ∧
    (Halts (step machine) blank ↔ (𝗡𝗙𝗖 ⊢ (⊥ : Sentence ℒₛₑₜ))) ∧
    ((¬ Halts (step machine) blank) ↔ Entailment.Consistent 𝗡𝗙𝗖) :=
  ⟨exact_text, (blank_equivalence agrees).symm.trans CountingMachine.blank_halts_iff_counting_refutes,
    (not_congr (blank_equivalence agrees).symm).trans CountingMachine.blank_nonhalting_iff_consistent⟩

#print axioms exact_text
#print axioms agrees
#print axioms verified
end Ax134
