import FromMachine
import Valuation

namespace FusionModel
open NFCS.Binary

/-- Interpret the entire first-order ZF language on the quotient of
    internally well-founded rooted graph codes, using ZF145 storage. -/
theorem from_nonhalt (h : ¬ Halts compact ⟨0,0,0⟩) :
    ∃ X : Type, ∃ r : X → X → Prop, ZF150.Laws r := by
  let s := separator (mt Points.literal_halts.mpr h)
  letI : Internal.World s.P := s.world
  letI : Internal.Slices s.P := s.slices
  exact ⟨Internal.V s.P,Internal.mem,Internal.model⟩

theorem refutation_halts (h : ZF150.Proof .bot) : Halts compact ⟨0,0,0⟩ := by
  apply Classical.byContradiction
  intro n
  obtain ⟨_,_,m⟩ := from_nonhalt n
  exact ZF150.no_refutation m h


theorem remaining :
    (Halts compact ⟨0,0,0⟩ ↔ ZF150.Inconsistent) ↔
      (¬ ZF150.Inconsistent → HasValuation) :=
  converse_criterion refutation_halts
end FusionModel
#print axioms FusionModel.from_nonhalt
#print axioms FusionModel.refutation_halts
#print axioms FusionModel.remaining
#check FusionModel.from_nonhalt
#check FusionModel.refutation_halts
#check FusionModel.remaining
