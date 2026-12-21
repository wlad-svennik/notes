import Symbols
namespace FixedFields
open CountUp (pair unpair pair_unpair wrap left_le right_le rest_le)
def tail (x : Nat) := (unpair x).2

theorem tri (x : Nat) : x ≤ x * (x+1) / 2 := by
  by_cases h : x = 0
  · simp [h]
  have := Nat.mul_le_mul_left x (show 2 ≤ x+1 by omega)
  omega

theorem half (x : Nat) : 2 * tail x ≤ x := by
  have e := pair_unpair x
  have := tri ((unpair x).1 + (unpair x).2)
  unfold pair at e
  unfold tail
  omega

theorem lower (x y u v : Nat) (h : x+y ≤ u+v) (g : y ≤ v) : pair x y ≤ pair u v := by
  have := Nat.mul_le_mul h (Nat.add_le_add_right h 1)
  unfold pair
  omega

theorem highest (x y : Nat) (p : x ≤ pair 0 y) : tail x ≤ y := by
  by_cases a : y < tail x
  case neg => omega
  have g : y+1 ≤ (unpair x).2 := a
  have := lower 0 (y+1) (unpair x).1 (unpair x).2 (by omega) g
  rw [pair_unpair] at this
  have r : pair (y+1) 0 ≤ pair 0 (y+1) := lower _ _ _ _ (by omega) (by omega)
  rw [wrap] at r
  omega

theorem diagonal {a b x : Nat} (p : pair (a+b) 0 ≤ x) (q : x ≤ pair a b) :
    a ≤ (unpair x).1 ∧ (unpair x).2 ≤ b := by
  obtain ⟨u,v,h⟩ : ∃ u v, unpair x = (u,v) := ⟨_,_,rfl⟩
  have m := pair_unpair x
  rw [h] at m ⊢
  change pair u v = x at m
  have eq : u+v = a+b := by
    by_cases hl : u+v < a+b
    · have t := lower u v 0 (u+v) (by omega) (by omega)
      have r := lower (u+v+1) 0 (a+b) 0 (by omega) (by omega)
      rw [wrap] at r
      omega
    by_cases hg : u+v > a+b
    · have t := lower a b 0 (a+b) (by omega) (by omega)
      have r := lower (a+b+1) 0 u v (by omega) (by omega)
      rw [wrap] at r
      omega
    omega
  simp only
  unfold pair at m q
  rw [eq] at m
  omega

theorem small_residue {a b x : Nat} (p : 4 ≤ a) (q : a < b)
    (r : x ≤ 2 * pair (a+b) 0) : tail (tail x) ≤ b := by
  by_cases bad : b < tail (tail x)
  case neg => omega
  have lo : pair 0 (b+1) ≤ tail x := by
    have hh : b+1 ≤ (unpair (tail x)).2 := bad
    have t := lower 0 (b+1) _ _ (show 0+(b+1) ≤ (unpair (tail x)).1+(unpair (tail x)).2 by omega) hh
    rw [pair_unpair] at t
    exact t
  have e : 2*(a+b) ≤ pair 0 (b+1) := by
    have h := Nat.mul_le_mul_left (b+1) (show 6 ≤ b+1+1 by omega)
    unfold pair
    rw [Nat.zero_add]
    omega
  have t := lower 0 (tail x) (unpair x).1 (unpair x).2 (by unfold tail;omega) (Nat.le_refl _)
  rw [pair_unpair] at t
  have u : 2*((a+b)*(a+b+1)) ≤ tail x*(tail x+1) := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul (by omega) (by omega)
  unfold pair at t r
  simp only [Nat.zero_add,Nat.add_zero] at t r
  omega
#print axioms small_residue
end FixedFields
