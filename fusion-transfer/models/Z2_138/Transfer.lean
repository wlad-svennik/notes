import Points
import Interpret
import Paths
/- Nonhalting gives a model of full two-sorted second-order arithmetic. -/
namespace Seven
open Internal
theorem world {P : Type} [Core P] (st : Doubles P) : ∃ W : World P, @Twice P W := by
  obtain ⟨l,r,ml,mr,on⟩ := projections st
  obtain ⟨W,_,_,hr,hm⟩ := toWorld ml mr on
  refine ⟨W,@Twice.mk P W ?_⟩
  intro f hf
  rw [hm] at hf
  obtain ⟨d,h⟩ := st f hf
  exact ⟨d,by rw [hr]; exact h⟩
end Seven
namespace FusionModel
open NFCS.Binary Internal

theorem from_nonhalt (h : ¬ Halts compact ⟨0,0,0⟩) :
    ∃ M : Arith.Structure, M.Laws true := by
  let s := Points.algebra.separator (mt Points.literal_halts.mpr h)
  letI := s.core
  obtain ⟨W,t⟩ := Seven.world (s.doubles Points.storageAction)
  letI := W
  letI := t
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
end FusionModel
#print axioms FusionModel.from_nonhalt
#print axioms FusionModel.refutation_halts
