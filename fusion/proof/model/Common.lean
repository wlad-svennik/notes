import Maximal
import Definable
import POPWIP

namespace FusionModel
open NFCS.Binary FusionSequents

/-- The literal equivalence concerns images of the actual point algebra,
    with actions indexed by names. It makes no assumption about a model
    of the intended object theory. -/
theorem nonhalt_iff : (¬ Halts compact ⟨0,0,0⟩) ↔ Nonempty Sep :=
  ⟨fun h => ⟨separator (mt Points.literal_halts.mpr h)⟩,
    fun ⟨s⟩ h => s.separated (congrArg s.π (Points.literal_halts.mp h))⟩

theorem popwip_iff : (¬ Proves [] (0,1)) ↔ Nonempty Sep :=
  (not_congr blank_popwip.symm).trans nonhalt_iff

/-- Every point-language formula with represented inputs has a positive
    name for its test on this very quotient. -/
theorem named_test (s : Sep) :
    letI : Internal.World s.P := s.world
    ∀ (a : Internal.Language.Formula s.P) (ρ : s.P → Nat → s.P),
      (∀ i, s.Map (fun x => ρ x i)) → ∃ c, 0<c ∧ ∀ x,
        s.lift c x = Internal.bit (Internal.Language.holds (ρ x) a) := by
  letI : Internal.World s.P := s.world
  intro a ρ m
  exact Internal.Language.test a ρ m

end FusionModel
#print axioms FusionModel.nonhalt_iff
#print axioms FusionModel.popwip_iff
#print axioms FusionModel.named_test
