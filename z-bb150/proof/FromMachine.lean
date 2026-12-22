import Power
import Inductive
namespace Internal
open World
noncomputable section
open Classical
variable {P : Type} [World P]
variable [Slices P]
set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

theorem infinity : ∃ w : V P, (∃ z, mem z w ∧ ∀ x, ¬ mem x z) ∧
    ∀ x, mem x w → ∃ y, mem y w ∧ ∀ t, mem t y ↔ mem t x ∨ t=x := by
  obtain ⟨s⟩ := seed (P:=P)
  obtain ⟨d,j,mj,w,f,c⟩ := graph (X:=s.Num) (R:=fun x y => s.Lt y x) s.small s.tnum
    (rel (R:=s.Lt) s.tlt projR projL) s.minimal
  have g (x) (h : s.Num x) : Good (pair d (j x)) := good_pair.mpr ⟨w,f x h⟩
  let v (x) (h : s.Num x) := obj (pair d (j x)) (g x h)
  have same : Joint (fun u => ∃ x, s.Num x ∧ u=pair d (j x)) := by
    apply oneJoint d
    rintro _ ⟨x,_,rfl⟩
    exact left _ _
  obtain ⟨a,e⟩ := rangeV s.small s.tnum (join (const d) mj) g same
  have m (x) (h : s.Num x) : mem (v x h) a := (e _).mpr ⟨x,h,rfl⟩
  have rule (t : V P) (x) (h : s.Num x) :
      mem t (v x h) ↔ ∃ y, ∃ hy : s.Num y, s.Lt y x ∧ t=v y hy := by
    rw [show v x h = obj (pair d (j x)) (g x h) from rfl,member]
    constructor
    · rintro ⟨u,k,rfl⟩
      obtain ⟨u,i,rfl⟩ := kid_pair.mp k
      obtain ⟨y,n,l,rfl⟩ := (c x u h).mp i
      exact ⟨y,n,l,rfl⟩
    · rintro ⟨y,n,l,rfl⟩
      exact ⟨_,kid_pair.mpr ⟨_,(c x _ h).mpr ⟨y,n,l,rfl⟩,rfl⟩,rfl⟩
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
      rcases (s.order n hi).mp l with z|rfl
      · exact .inl ⟨_,n,z,rfl⟩
      · exact .inr rfl
    · rintro (⟨y,n,l,rfl⟩|rfl)
      · exact ⟨y,n,s.nextLt l,rfl⟩
      · exact ⟨_,hi,s.first _,rfl⟩

theorem model : Zermelo.Laws (mem (P:=P)) :=
  ⟨ext,empty,pairing,unionV,power,infinity,foundation,separation⟩

end
end Internal
#print axioms Internal.infinity
#print axioms Internal.model
