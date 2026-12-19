import CascadeProof
namespace Cascade
open CountUp (I E)
structure Base (V : Type) where
 ap : V → V → V
 z : V
 a : V
 n : V
 k : V → V
 H : V → V
 w : V → V → V
 fix : ap z z = z
 sep : z ≠ a
 kprop : ∀ x y, ap (k x) y = x
 extract : ∀ x, ap z (H x) = k x
 abs : ∀ c t x, ap (ap (ap a c) t) x = ap (ap c (H x)) (ap t x)
 yes : ∀ x u, ap (ap (H x) x) u = u
 off : ∀ x y, x ≠ y → ∀ u, ap (ap (H x) y) u = n
 witness : ∀ x y, ap x (w x y) = ap y (w x y) → x = y
variable {V : Type} (m : Base V)
local infixl:70 " ⋆ " => ap
def value (n : Nat) : V :=
 if _p : 0<n then
  if n=1 then m.a
  else if n%2=0 then m.ap (value (snd n)) (value (fst n))
  else if snd n=0 then m.H (value (fst n))
  else m.w (value (fst n)) (value (snd n))
 else m.z
termination_by n
decreasing_by all_goals first | exact (smaller n _p).1 | exact (smaller n _p).2
theorem vzero : value m 0=m.z := by rw [value];rfl
theorem vone : value m 1=m.a := by rw [value];rfl
theorem vap (x y : Nat) : value m (x ⋆ y) = m.ap (value m x) (value m y) := by
 rw [a_eq]
 have ⟨p,q,e⟩ := unI y x
 by_cases z : I y x = 0
 · have l := CountUp.le_left y x
   have r := CountUp.le_right y x
   obtain ⟨rfl,rfl⟩ : x=0 ∧ y=0 := by omega
   change value m 0 = _
   rw [vzero,m.fix]
 · rw [value,dite_eq_left (by omega),ite_eq_right (by omega),ite_eq_left e,p,q]
theorem vw (x y : Nat) (p : 0<y) : value m (h x y)=m.w (value m x) (value m y) := by
 rw [h_eq]
 have ⟨u,v,e⟩ := unE x y
 have g := CountUp.le_right x y
 have b : 1 < E x y := by unfold E;omega
 rw [value,dite_eq_left (by omega),ite_eq_right (by omega),ite_eq_right (by omega),u,v,
   ite_eq_right (by omega)]
theorem vh (x : Nat) (p : 0<x) : value m (H x)=m.H (value m x) := by
 rw [H,h_eq]
 have ⟨u,v,e⟩ := unE x 0
 have g := CountUp.le_left x 0
 have b : 1 < E x 0 := by unfold E;omega
 rw [value,dite_eq_left (by omega),ite_eq_right (by omega),ite_eq_right (by omega),u,v,
    ite_eq_left rfl]
theorem vk (x : Nat) (p : 0<x) : value m (K x)=m.k (value m x) := by
 rw [K,vap,vzero,vh m _ p,m.extract]
theorem numeric : Rows (fun x y => value m x=value m y) := by
 constructor
 · intro x y z t p _ eq
   rw [vap,vap,vk m _ (pl _ p),m.kprop,vap,eq]
 · intro x y c b p _ eq
   rw [vap,vap,vh m _ p,vap,vap,vap,vap,vone,eq,m.abs]
 · intro x y p
   rw [T,vap,vap,vh m _ p,m.yes]
 · intro x y u _ _ f g
   exact Eq.trans f g.symm
 · intro x y u p
   simp only [look,T,vap,vh m (x ⋆ h y x) (pl _ p),vw m y x p,vh m x p]
   by_cases q : value m y = value m x
   · rw [q,m.yes,m.yes]
   · have f := mt (m.witness _ _) q
     rw [m.off _ _ (Ne.symm f),m.off _ _ (Ne.symm q)]
include m in
theorem exclude : ¬Generated 3 :=
 criterion.mpr ⟨_,numeric m,by rw [vzero,vone]; exact m.sep⟩
#print axioms exclude
end Cascade
