import Budget142
namespace Ranked133
open CountUp (pair unpair unpair_pair)
open FixedFields (tail half highest lower)
set_option maxHeartbeats 2000000

def decode : Nat → Nat → Cmd
  | 0,a => .man a
  | 1,a => .mode a
  | k+2,a => .ax a k

theorem fetch_pair (f a x : Nat) : fetch (pair f (pair a x)) = (decode f a,x) := by
  simp only [fetch,unpair_pair]
  cases f with
  | zero => rfl
  | succ f => cases f <;> rfl

theorem shift_pair (a x d : Nat) (h : d ≤ x) :
    pair a x - d = pair (a+d) (x-d) := by
  unfold pair
  rw [show a+d+(x-d) = a+x by omega]
  omega

theorem shifted (f a x d : Nat) (h : d ≤ x) :
    fetch (pair f (pair a x) - d) = (decode (f+d) (a+d),x-d) := by
  rw [shift_pair _ _ _ (Nat.le_trans h (CountUp.right_le _ _)),shift_pair _ _ _ h,fetch_pair]

theorem Ends.peel {m : M} {x w r c z} (p : Ends m x w r) (e : fetch x = (c,z))
    (h : stop m c = false) : ∃ u, w = c::u ∧ Ends (step m c) z u r := by
  cases p with
  | last g => rw [e] at g; simp [h] at g
  | more _ q => rw [e] at q ⊢; exact ⟨_,rfl,q⟩

theorem Ends.ax {m : M} {x w r a k z} (p : Ends m x w r) (e : fetch x = (.ax a k,z)) :
    ∃ u, w = .ax a k::u ∧ Ends (step m (.ax a k)) z u r :=
  p.peel e rfl

theorem low_tail {f y d : Nat} (hf : f ≤ y) (hy : y < d) :
    tail (pair f y - d) < 2*d := by
  have := highest (pair f y - d) (f+y)
    (Nat.le_trans (Nat.sub_le _ _) (lower _ _ _ _ (by omega) (by omega)))
  omega

theorem short_jump {m : M} {x w r d} (p : Ends m x w r)
    (t : m.t=0) (a : m.p=0) (hd : 128 < d) (h : tail x < 2*d) :
    4*(1+(run m w).t) ≤ d := by
  have e := p.cost
  have sq := budget_square x
  by_cases hh : 32 ≤ budget x
  · have := Nat.mul_le_mul_right (budget x) hh
    omega
  · omega

/-- The first field unable to absorb the shift is either a tag or its
argument. In the second case the already shifted tag forces AX. -/
theorem underflow {m : M} {f a y d r : Nat} {u : Word}
    (p : Ends m (pair f (pair a y)-d) u r) (hf : f ≤ pair a y) (ha : a ≤ y)
    (t : m.t=0) (b : m.p=0) (hd : 128 < d) (hy : y < d) :
    4*(1+(run m u).t) ≤ d := by
  by_cases g : d ≤ pair a y
  · have hz := low_tail ha hy
    let z := pair a y-d
    have e : fetch (pair f (pair a y)-d) =
        (.ax (unpair z).1 (f+d-2),tail z) := by
      rw [shift_pair _ _ _ g,show f+d = (f+d-2)+2 by omega]
      change fetch (pair _ z) = _
      rw [fetch,unpair_pair]
      rfl
    obtain ⟨v,rfl,q⟩ := p.ax e
    rw [run]
    have h : tail z < 2*d := hz
    exact short_jump q rfl rfl hd (by have := half (tail z);omega)
  · exact short_jump p t b hd (low_tail hf (by omega))

def Large (x : Nat) : Prop := ∀ {d : Nat} {m : M} {w r}, 128 < d → d ≤ x →
  m.t = 0 → m.p = 0 → Ends m (x-d) w r → 4*(1+(run m w).t) ≤ d

theorem Large.extend {y : Nat} (h : Large y) {f a : Nat}
    (hf : f ≤ pair a y) (ha : a ≤ y) : Large (pair f (pair a y)) := by
  intro d m w r hd _ t b p
  by_cases hy : d ≤ y
  · have e := shifted f a y d hy
    rw [show f+d = (f+d-2)+2 by omega,decode] at e
    obtain ⟨v,rfl,q⟩ := p.ax e
    rw [run]
    exact h hd hy rfl rfl q
  · exact underflow p hf ha t b hd (by omega)
end Ranked133
