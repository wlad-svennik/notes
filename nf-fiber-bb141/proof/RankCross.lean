import RankGuard
import Crossing142

/-! A non-AX command at the start of an epoch can leave a residual as
large as the diagonal number. Near the target, such a command occurs at
the end of a diagonal. Its successor lies strictly inside the following
diagonal, and therefore starts with AX. In at most two steps the cursors
are back inside the loading interval. -/
namespace RankField
open CountUp (pair unpair wrap pair_unpair)
open FixedFields (tail highest lower diagonal)
open Ranked133 (budget budget_square)
open TenMachines.Crossing (Run straddle)
set_option maxHeartbeats 2500000

theorem base (a b : Nat) : pair a b = pair (a+b) 0+b := by simp [pair]

theorem next_base (a : Nat) : pair (a+1) 0 = pair a 0 + a+1 := by
  rw [wrap,base 0 a,Nat.zero_add]

theorem boundary (k : Nat) : target k = pair (2*k+3) 0 + k := by
  rw [target,base,show k+3+k = 2*k+3 by omega]

theorem first_tail {x k : Nat} (h : x ≤ 2*target k) : tail x ≤ 3*k+6 := by
  apply highest
  apply Nat.le_trans h
  unfold target pair
  rw [Nat.zero_add, show (k+3+k)*(k+3+k+1) = 4*(k*k)+14*k+12 by grind,
    show (3*k+6)*(3*k+6+1) = 9*(k*k)+39*k+42 by grind]
  omega

theorem second_tail {x k : Nat} (hk : 8192 ≤ k) (h : x ≤ 2*target k) :
    1+tail (tail x) ≤ k/16 := by
  have h1 := first_tail h
  have sq := budget_square x
  have bz : tail (tail x) ≤ budget x := Nat.le_add_left _ _
  by_cases hh : 256 ≤ budget x
  · have := Nat.mul_le_mul_right (budget x) hh
    omega
  · omega

theorem edge {x a : Nat} (lo : pair (a+1) 0 ≤ x) (h : (unpair x).1 ≤ 1) :
    a ≤ tail x := by
  by_cases small : tail x < a
  · unfold tail at small
    have u := lower (unpair x).1 (unpair x).2 0 a (by omega) (by omega)
    rw [pair_unpair] at u
    rw [wrap] at lo
    omega
  · omega

theorem rebound {x y n k : Nat} (hk : 8192 ≤ k)
    (lo : target k-k ≤ x) (hi : x ≤ 2*target k) (h : (unpair x).1 ≤ 1)
    (l : target k-k+k/16 ≤ n+1) (u : n < target k-k+2*(k/16)+1)
    (e : y=n+1+tail x) : 2 ≤ (unpair y).1 := by
  have lim := first_tail hi
  rw [boundary] at l u lo
  have low := edge (a:=2*k+2) (by change pair (2*k+3) 0 ≤ x;omega) h
  have b := next_base (2*k+3)
  have p : pair (2+(2*k+2)) 0 ≤ y := by
    rw [show 2+(2*k+2) = 2*k+3+1 by omega]
    omega
  have q : y ≤ pair 2 (2*k+2) := by
    rw [base,show 2+(2*k+2) = 2*k+3+1 by omega]
    omega
  exact (diagonal p q).1

/-- Bounds specialized to a one-field decoder. -/
structure Window (s : Run) (k : Nat) : Prop where
  height : 8192 ≤ k
  envelope : ∀ i, s.w i ≤ 2*s.n i
  cap : ∀ i, s.n i ≤ target k → s.t i ≤ k/16
  residue : ∀ i, s.n i ≤ target k →
    s.r i ≤ k/16 ∨ ((unpair (s.w i)).1 ≤ 1 ∧ s.r i=tail (s.w i))
  clear : ∀ i, target k-k ≤ s.w i → s.w i ≤ target k → s.r i = 0
  gradual : ∀ i, target k-k ≤ s.w i → s.w i < target k →
    s.t i = 0 ∨ 4*(1+s.t i) ≤ target k-s.w i

namespace Window
variable {s : Run} {k : Nat}
theorem enter (a : Window s k) (start : s.n 0 < target k-k) :
    ∃ j, target k-k ≤ s.w j ∧ s.w j < target k ∧
      target k-k ≤ s.w (j+1) ∧ s.w (j+1) < target k ∧
      target k-s.w j ≤ 2*(target k-s.w (j+1)) := by
  have hk := a.height
  have big := boundary k
  obtain ⟨i, _, low, high⟩ := straddle s (start:=0) (x:=target k-k+2*(k/16)+1) (by omega)
  have t := a.cap i (by omega)
  have n := s.nextN i
  have w := s.nextW i
  have wi : target k-k ≤ s.w i := by
    cases i with
    | zero => omega
    | succ j =>
      have := s.nextN j
      have := s.nextW j
      have := a.cap j (by omega)
      omega
  have r : s.r (i+1) ≤ k/16 := by
    rcases a.residue i (by omega) with h | ⟨h,e⟩
    · have := a.clear (i+1) (by omega) (by omega)
      omega
    · have tag := rebound (y:=s.w (i+1)) (n:=s.n i) hk wi
        (by have := a.envelope i;omega) h (by omega) low (by omega)
      rcases a.residue (i+1) (by omega) with h' | ⟨h',_⟩ <;> omega
  have t' := a.cap (i+1) (by omega)
  have n' := s.nextN (i+1)
  have w' := s.nextW (i+1)
  have zero := a.clear (i+1+1) (by omega) (by omega)
  have w'' := s.nextW (i+1+1)
  refine ⟨i+1+1,?_⟩
  repeat' constructor <;> omega

/-- The local descent after entry uses the same two-cursor estimate as
the two-field machine, with no restriction on residuals outside the window. -/
theorem cross (a : Window s k) (j : Nat)
    (lo : target k-k ≤ s.w j) (hi : s.w j < target k)
    (lo' : target k-k ≤ s.w (j+1)) (hi' : s.w (j+1) < target k)
    (ratio : target k-s.w j ≤ 2*(target k-s.w (j+1))) :
    ∃ i, s.w i = target k := by
  generalize dist : target k-s.w (j+1) = d
  induction d using Nat.strongRecOn generalizing j with
  | ind d ih =>
    have jump : s.w (j+1+1) = s.w (j+1) + 1 + s.t j := by
      have := a.clear j lo (Nat.le_of_lt hi)
      have := a.clear (j+1) lo' (Nat.le_of_lt hi')
      have := s.nextN j
      have := s.nextW j
      have := s.nextW (j+1)
      omega
    have step : s.w (j+1+1) = target k ∨
        (s.w (j+1+1) < target k ∧ target k-s.w (j+1) ≤ 2*(target k-s.w (j+1+1))) := by
      rcases a.gradual j lo hi with h|h <;> omega
    rcases step with hit | ⟨strict, bound⟩
    · exact ⟨j+1+1,hit⟩
    · exact ih (target k-s.w (j+1+1)) (by omega) (j+1) lo' hi' (by omega) strict bound rfl

theorem reaches (a : Window s k) (start : s.n 0 < target k-k) :
    ∃ i, s.w i = target k := by
  obtain ⟨j,lo,hi,lo',hi',ratio⟩ := a.enter start
  exact a.cross j lo hi lo' hi' ratio

#print axioms reaches
end Window
end RankField

