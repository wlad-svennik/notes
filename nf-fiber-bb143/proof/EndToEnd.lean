import FromSurjection
import Early143
import Serialize
import Numerical
import WeakCalibration
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
namespace Fiber
open NFCS.Binary Gate42

/-- The model here is over an arbitrary small carrier, with no coding or
    computability requirements on its operations. -/
def HasPackedModel : Prop := ∃ V : Type, Nonempty (Packed V)

theorem nonhalting_of_packed (h : HasPackedModel) : ¬ Halts compact ⟨0,0,0⟩ := by
  obtain ⟨V,⟨m⟩⟩ := h
  exact nonhalt_of_reader_model m

theorem nonhalting_of_surjection {V : Type} [SetStructure V] [Nonempty V]
    [V↓[ℒₛₑₜ] ⊧* 𝗡𝗙] (h : CompactCS.SurjectionPrinciple V) :
    ¬Halts compact ⟨0,0,0⟩ :=
  nonhalting_of_packed ⟨V,CompactCS.constructs h⟩

#print axioms nonhalting_of_surjection
#print axioms Published.file_matches
#print axioms NFCS.Binary.render_exact
end Fiber
