import Valuation
import Interpret
import Paths

namespace FusionModel
open NFCS.Binary Internal

theorem from_nonhalt (h : ¬ Halts compact ⟨0,0,0⟩) :
    ∃ M : Arith.Structure, M.Laws true := by
  obtain ⟨s⟩ := nonhalt_iff.mp h
  letI : World s.P := s.world
  letI : Twice s.P := s.twice
  letI := Paths.iteration s.P
  letI := Paths.subsets s.P
  obtain ⟨o⟩ := Numbers.ops (P:=s.P)
  exact ⟨_,o.laws (Numbers.secondOrder s.P)⟩

theorem refutation_halts (h : Arith.Proof (b:=true) .bot) :
    Halts compact ⟨0,0,0⟩ := by
  apply Classical.byContradiction
  intro n
  obtain ⟨M,m⟩ := from_nonhalt n
  exact M.no_refutation m h

theorem remaining :
    (Halts compact ⟨0,0,0⟩ ↔ Arith.Inconsistent true) ↔
      (¬ Arith.Inconsistent true → HasValuation) :=
  converse_criterion refutation_halts
end FusionModel
#print axioms FusionModel.from_nonhalt
#print axioms FusionModel.refutation_halts
#print axioms FusionModel.remaining
#check FusionModel.from_nonhalt
#check FusionModel.refutation_halts
#check FusionModel.remaining
