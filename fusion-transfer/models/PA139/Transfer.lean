import Valuation
import Interpret
import Ranges

namespace FusionModel
open NFCS.Binary Internal

theorem from_nonhalt (h : ¬ Halts compact ⟨0,0,0⟩) :
    ∃ M : Arith.Structure, M.Laws false := by
  obtain ⟨s⟩ := nonhalt_iff.mp h
  letI : World s.P := s.world
  letI : Labels s.P := s.labels
  letI := Ranges.iteration s.P
  obtain ⟨o⟩ := Numbers.ops (P:=s.P)
  exact ⟨_,o.laws (Numbers.firstOrder s.P)⟩

theorem refutation_halts (h : Arith.Proof (b:=false) .bot) :
    Halts compact ⟨0,0,0⟩ := by
  apply Classical.byContradiction
  intro n
  obtain ⟨M,m⟩ := from_nonhalt n
  exact M.no_refutation m h

theorem remaining :
    (Halts compact ⟨0,0,0⟩ ↔ Arith.Inconsistent false) ↔
      (¬ Arith.Inconsistent false → HasValuation) :=
  converse_criterion refutation_halts
end FusionModel
#print axioms FusionModel.from_nonhalt
#print axioms FusionModel.refutation_halts
#print axioms FusionModel.remaining
#check FusionModel.from_nonhalt
#check FusionModel.refutation_halts
#check FusionModel.remaining
