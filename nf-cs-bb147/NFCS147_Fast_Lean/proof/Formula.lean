import Raw
namespace Tiny
open CountUp (I E)
open Cascade (fst snd smaller unI unE)
variable (r : Nat → Nat → Prop)
def ev (n : Nat) : Prop :=
 if _p : 0<n then
   if n%2=0 then r (fst n) (snd n)
   else 1 < snd n ∧ (ev (fst n) → ev (snd n))
 else r 0 0
termination_by n
decreasing_by all_goals first | exact (smaller n _p).1 | exact (smaller n _p).2

theorem atom (x y) : ev r (I x y) ↔ r x y := by
 have ⟨p,q,e⟩ := unI x y
 by_cases z : I x y = 0
 · have g := CountUp.le_left x y
   have f := CountUp.le_right x y
   obtain ⟨rfl,rfl⟩ : x=0 ∧ y=0 := by omega
   rw [z,ev];rfl
 · rw [ev,dite_eq_left (by omega),ite_eq_left e,p,q]
theorem arrow (x y) : ev r (E x y) ↔ 1 < y ∧ (ev r x → ev r y) := by
 have ⟨p,q,e⟩ := unE x y
 rw [ev,dite_eq_left (by unfold E;omega),ite_eq_right (by omega),p,q]
theorem left {x} (y) (p : 0<x) : 1<I x y := by
 have z := CountUp.le_left x y
 have e := (unI x y).2.2
 omega
theorem right (x) {y} (p : 0<y) : 1<I x y := by
 have z := CountUp.le_right x y
 have e := (unI x y).2.2
 omega
theorem gt (x) {y} (p : 1<y) : 1<E x y := by
 have z := CountUp.le_right x y
 unfold E
 omega
theorem mp {a b} (h : ev r (E a b)) (g : ev r a) : ev r b :=
 ((arrow r a b).mp h).2 g
theorem avoid1 : ¬ev r 1 := fun p => Nat.not_lt_zero 1 ((arrow r 0 0).mp p).1
theorem avoid3 : ¬ev r 3 := fun p => Nat.lt_irrefl 1 ((arrow r 0 1).mp p).1
#print axioms avoid1
#print axioms avoid3
end Tiny
