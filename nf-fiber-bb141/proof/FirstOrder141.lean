import Verified141
import Check141

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
namespace CS141
set_option autoImplicit false

/-- The packed OpenTuring machine starts with a blank tape. -/
theorem stops_iff_nfcs_refutation :
    TenMachines.Stops machine ↔ (𝗡𝗙𝗔 ⊢ (⊥ : Sentence ℒₛₑₜ)) :=
  stops_iff_generated.trans Fiber.generated_iff_nfcs_refutation

/-- The consistency criterion for the exact text of the published machine. -/
theorem file141 :
    TenMachines.Exact machine 141 (include_str "machine.tm") ∧
    (TenMachines.Stops machine ↔ (𝗡𝗙𝗔 ⊢ (⊥ : Sentence ℒₛₑₜ))) ∧
    ((¬ TenMachines.Stops machine) ↔ Entailment.Consistent 𝗡𝗙𝗔) :=
  ⟨exact_text, stops_iff_nfcs_refutation,
    (not_congr agreement).trans Fiber.nonhalting_iff_consistent_nfcs⟩

#check stops_iff_nfcs_refutation
#check file141
#print axioms Fiber.file141
#print axioms stops_iff_nfcs_refutation
#print axioms file141
end CS141
