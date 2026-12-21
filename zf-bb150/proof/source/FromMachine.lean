import Power150
import Inductive150
import Maximal
namespace Internal
open World
noncomputable section
open Classical
variable {P : Type} [World P]
set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

theorem infinity : ∃ w : V P, (∃ z, mem z w ∧ ∀ x, ¬ mem x z) ∧
    ∀ x, mem x w → ∃ y, mem y w ∧ ∀ t, mem t y ↔ mem t x ∨ t=x := by
  obtain ⟨s⟩ := seed (P:=P)
  obtain ⟨d,w,f,c⟩ := graph (X:=s.Num) (R:=fun x y => s.Lt y x) s.small s.tnum
    (rel (R:=s.Lt) s.tlt projR projL) s.minimal
  have g (x) (h : s.Num x) : Good (pair d x) := good_pair.mpr ⟨w,(f x).mpr h⟩
  let v (x) (h : s.Num x) := obj (pair d x) (g x h)
  obtain ⟨a,e⟩ := rangeV s.small s.tnum (join (const d) input) g
  have m (x) (h : s.Num x) : mem (v x h) a := (e _).mpr ⟨x,h,rfl⟩
  have rule (t : V P) (x) (h : s.Num x) :
      mem t (v x h) ↔ ∃ y, ∃ hy : s.Num y, s.Lt y x ∧ t=v y hy := by
    rw [show v x h = obj (pair d x) (g x h) from rfl,member]
    constructor
    · rintro ⟨u,k,rfl⟩
      obtain ⟨y,i,rfl⟩ := kid_pair.mp k
      obtain ⟨n,l⟩ := (c x y h).mp i
      exact ⟨y,n,l,rfl⟩
    · rintro ⟨y,n,l,rfl⟩
      exact ⟨_,kid_pair.mpr ⟨y,(c x y h).mpr ⟨n,l⟩,rfl⟩,rfl⟩
  refine ⟨a,⟨_,m _ s.z,?_⟩,?_⟩
  · intro t i
    obtain ⟨y,n,l,_⟩ := (rule t _ s.z).mp i
    exact s.no_lt n l
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := (e x).mp hx
    refine ⟨_,m _ (s.succ hi),?_⟩
    intro t
    change mem t (v _ (s.succ hi)) ↔ mem t (v i hi) ∨ t=v i hi
    rw [rule t _ (s.succ hi),rule t _ hi]
    constructor
    · rintro ⟨y,n,l,rfl⟩
      rcases (s.order n _).mp l with z|rfl
      · exact .inl ⟨_,n,z,rfl⟩
      · exact .inr rfl
    · rintro (⟨y,n,l,rfl⟩|rfl)
      · exact ⟨y,n,s.nextLt l,rfl⟩
      · exact ⟨_,hi,s.first _,rfl⟩

theorem model : ZF150.Laws (mem (P:=P)) :=
  ⟨ext,empty,pairing,unionV,power,infinity,foundation,separation,replacement⟩

open NFCS.Binary
/-- A set-sized model extracted directly from the absence of a halting run. -/
theorem from_nonhalt (h : ¬ Halts compact ⟨0,0,0⟩) :
    ∃ X : Type, ∃ r : X → X → Prop, ZF150.Laws r := by
  let s := ImagePoints.separator (mt Fusion.blank_iff.mpr h)
  letI : World s.P := s.world
  exact ⟨V s.P,mem,model⟩

theorem refutation_halts (h : ZF150.Inconsistent) : Halts compact ⟨0,0,0⟩ := by
  apply Classical.byContradiction
  intro i
  obtain ⟨_,_,m⟩ := from_nonhalt i
  exact ZF150.no_refutation m h
#print axioms infinity
#print axioms model
#print axioms from_nonhalt
#print axioms refutation_halts

end
end Internal
