import FromMachine
import Valuation

namespace FusionModel
open NFCS.Binary

/-- Interpret the entire first-order language of Z on the quotient of
    internally well-founded rooted graph codes, using Z150 slice storage. -/
theorem from_nonhalt (h : ¬ Halts compact ⟨0,0,0⟩) :
    ∃ X : Type, ∃ r : X → X → Prop, Zermelo.Laws r := by
  let s := separator (mt Points.literal_halts.mpr h)
  letI : Internal.World s.P := s.world
  letI : Internal.Slices s.P := s.slices
  exact ⟨Internal.V s.P,Internal.mem,Internal.model⟩

theorem refutation_halts (h : Zermelo.Proof .bot) : Halts compact ⟨0,0,0⟩ := by
  apply Classical.byContradiction
  intro n
  obtain ⟨_,_,m⟩ := from_nonhalt n
  exact Zermelo.no_refutation m h

theorem remaining :
    (Halts compact ⟨0,0,0⟩ ↔ Zermelo.Inconsistent) ↔
      (¬ Zermelo.Inconsistent → HasValuation) :=
  converse_criterion refutation_halts
end FusionModel
#print axioms FusionModel.from_nonhalt
#print axioms FusionModel.refutation_halts
#print axioms FusionModel.remaining
#check FusionModel.from_nonhalt
#check FusionModel.refutation_halts
#check FusionModel.remaining
