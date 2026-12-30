import Bands133
namespace Ranked133
open Port133
open CountUp (pair stack unpair_pair left_le rest_le)

def carry (n : Nat) (m : M) : M := {m with s := m.s ++ [n+1]}
def regs (n : Nat) (m : M) := pack (carry n m)
theorem live (n : Nat) (m : M) : (regs n m).l ≠ 0 := by
  have pos (x y) : pair x y ≠ 0 ↔ x ≠ 0 ∨ y ≠ 0 := by
    have := left_le x y
    have := rest_le (pair x y)
    rw [unpair_pair] at this
    constructor
    · intro h
      by_cases e : x=0
      · exact .inr (by intro a;rw [a,e] at h;contradiction)
      · exact .inl e
    · omega
  obtain ⟨t,l,h,p⟩ := m
  change stack (l ++ [n+1]) ≠ 0
  induction l with
  | nil => exact (pos _ _).mpr (.inl (Nat.succ_ne_zero _))
  | cons x l ih => exact (pos _ _).mpr (.inr ih)

theorem feed_carry (n t l) (h : l ≠ []) :
    feed t (l ++ [n+1]) = carry n (feed t l) := by
  cases l
  · contradiction
  · rfl

theorem transported (n : Nat) (m : M) (c : Cmd) :
    if stop m c then
      let r := pack (step (carry n m) c)
      r.l=0 ∧ r.h=n+1 ∧ r.p=(step m c).p ∧ r.t=(step m c).t
    else step (carry n m) c = carry n (step m c) := by
  obtain ⟨t,l,h,p⟩ := m
  cases c with
  | man d =>
    cases l <;> simp [stop,step,carry,feed,pack,stack]
  | mode d =>
    cases l <;> simp [stop,step,carry,feed,pack,stack] <;> rfl
  | ax d k =>
    have g := feed_carry n 0 (gen h (p+d) k ++ CountUp.E 0 h :: t::l) (by simp)
    simpa only [stop,Bool.false_eq_true,ite_false,step,carry,List.append_assoc,List.cons_append] using g

#print axioms transported
end Ranked133
