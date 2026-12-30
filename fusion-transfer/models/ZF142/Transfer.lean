import Points
import SetModel
/- Nonhalting gives a model of ZF. -/
namespace Seven
open Internal
theorem slices {P : Type} [Core P] (N : Names P) :
    ∃ W : World P, @Slices P W := by
  have st := fun f hf => uniform N f hf
  obtain ⟨l,r,ml,mr,on⟩ := projections st
  obtain ⟨W,_,_,hr,hm⟩ := toWorld ml mr on
  refine ⟨W,@Slices.mk P W ?_⟩
  intro f hf
  rw [hm] at hf
  obtain ⟨d,h⟩ := st f hf
  refine ⟨d,?_⟩
  rw [hr,hm]
  exact h
theorem Alg.laws {V : Type} (A : Alg V) (ne : A.pt 0 ≠ A.pt 1) :
    ∃ X : Type, ∃ r : X → X → Prop, ZF150.Laws r := by
  let s := A.separator ne
  letI := s.core
  obtain ⟨W,h⟩ := slices s.names
  exact ⟨Internal.V s.P,Internal.mem,Internal.model⟩
end Seven
namespace FusionModel
open NFCS.Binary
/-- Interpret first-order ZF on well-founded rooted graph codes over the
    maximal quotient of the point algebra of the seven rows. -/
theorem from_nonhalt (h : ¬ Halts compact ⟨0,0,0⟩) :
    ∃ X : Type, ∃ r : X → X → Prop, ZF150.Laws r :=
  Points.algebra.laws (mt Points.literal_halts.mpr h)
theorem refutation_halts (h : ZF150.Proof .bot) : Halts compact ⟨0,0,0⟩ := by
  apply Classical.byContradiction
  intro n
  obtain ⟨_,_,m⟩ := from_nonhalt n
  exact ZF150.no_refutation m h
end FusionModel
#print axioms FusionModel.from_nonhalt
#print axioms FusionModel.refutation_halts
