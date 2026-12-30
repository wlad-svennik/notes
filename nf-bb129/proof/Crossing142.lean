import Std

/-! The interval argument in Reset.md for the reset which keeps the old top.
The bounds on the decoded word are hypotheses. No monotonicity assumption on
the sequence of cursors is needed, even before entering the interval. -/
namespace TenMachines.Crossing

/-- Epoch number stored below the stack, input cursor, final residue and top.
The physical stack sentinel in epoch i is n i + 1. -/
structure Run where
  n : Nat → Nat
  w : Nat → Nat
  r : Nat → Nat
  t : Nat → Nat
  nextN : ∀ i, n (i+1) = n i + 1 + t i
  nextW : ∀ i, w (i+1) = n i + 1 + r i

/-- Bounds needed for the interval of width b ending at target N.
In Reset.md the global bound D is 3k. The small-distance estimate only
needs to be known strictly below the target. -/
structure Bounds (s : Run) (N b D : Nat) : Prop where
  size : b ≤ N
  width : 4*D + 4 ≤ b
  globalBound : ∀ i, s.n i ≤ N → s.r i ≤ D ∧ s.t i ≤ D
  clear : ∀ i, N-b ≤ s.w i → s.w i ≤ N → s.r i = 0
  small : ∀ i, N-b ≤ s.w i → s.w i < N → N-s.w i ≤ 128 → s.t i = 0
  large : ∀ i, N-b ≤ s.w i → s.w i < N → 128 < N-s.w i →
    4*(1+s.t i) ≤ N-s.w i

variable {s : Run} {N b D : Nat}

/-- Find an adjacent pair of epochs straddling any later threshold. -/
theorem straddle (s : Run) {start x : Nat} (h : s.n start < x) :
    ∃ i, start ≤ i ∧ s.n i < x ∧ x ≤ s.n (i+1) := by
  have growth (i : Nat) : i ≤ s.n i := by
    induction i with
    | zero => omega
    | succ i ih => have := s.nextN i; omega
  have find (k : Nat) (lo : start ≤ k) (hi : x ≤ s.n k) :
      ∃ i, start ≤ i ∧ s.n i < x ∧ x ≤ s.n (i+1) := by
    induction k with
    | zero =>
      have e : start = 0 := by omega
      subst start
      omega
    | succ k ih =>
      have lt : start ≠ k+1 := by
        intro e
        rw [e] at h
        omega
      by_cases p : s.n k < x
      · exact ⟨k, by omega, p, hi⟩
      · exact ih (by omega) (by omega)
  exact find x (by have := growth start; omega) (growth x)

/-- The first threshold crossing supplies two consecutive cursors in the
interval with the factor-two bound on their distances. -/
theorem enter (a : Bounds s N b D) {start : Nat}
    (before : s.n start < N-b+D) :
    ∃ j, start < j ∧
      N-b+D ≤ s.n j ∧ s.n j ≤ N-b+2*D+1 ∧
      N-b ≤ s.w j ∧ s.w j ≤ N-b+3*D+1 ∧ s.w j < N ∧
      N-b+D+1 ≤ s.w (j+1) ∧ s.w (j+1) ≤ N-b+2*D+2 ∧ s.w (j+1) < N ∧
      N-s.w j ≤ 2*(N-s.w (j+1)) := by
  obtain ⟨i, start_le, low, high⟩ := straddle s before
  have size := a.size
  have width := a.width
  obtain ⟨hr, ht⟩ := a.globalBound i (by omega)
  have hn := s.nextN i
  have hw := s.nextW i
  have zero := a.clear (i+1) (by omega) (by omega)
  have hw' := s.nextW (i+1)
  refine ⟨i+1, ?_⟩
  repeat' constructor <;> omega

/-- Once both residues vanish, the next jump uses the top from two
cursor positions earlier. -/
theorem lagged (a : Bounds s N b D) {i : Nat}
    (lo : N-b ≤ s.w i) (hi : s.w i ≤ N)
    (lo' : N-b ≤ s.w (i+1)) (hi' : s.w (i+1) ≤ N) :
    s.w (i+2) = s.w (i+1) + 1 + s.t i := by
  have h := a.clear i lo hi
  have h' := a.clear (i+1) lo' hi'
  have hn := s.nextN i
  have hw := s.nextW i
  have hw' := s.nextW (i+1)
  change s.w (i+1+1) = _
  omega

/-- Strong induction on the second distance. When it is one, the preceding
distance is at most two and the next jump is exactly one. -/
theorem cross (a : Bounds s N b D) (j : Nat)
    (lo : N-b ≤ s.w j) (hi : s.w j < N)
    (lo' : N-b ≤ s.w (j+1)) (hi' : s.w (j+1) < N)
    (ratio : N-s.w j ≤ 2*(N-s.w (j+1))) :
    ∃ k, j+1 < k ∧ s.w k = N := by
  generalize dist : N-s.w (j+1) = d
  induction d using Nat.strongRecOn generalizing j with
  | ind d ih =>
    have jump := lagged a lo (Nat.le_of_lt hi) lo' (Nat.le_of_lt hi')
    have step : s.w (j+2) = N ∨
        (s.w (j+2) < N ∧ N-s.w (j+1) ≤ 2*(N-s.w (j+2))) := by
      by_cases h : N-s.w j ≤ 128
      · have := a.small j lo hi h
        omega
      · have := a.large j lo hi (by omega)
        omega
    rcases step with hit | ⟨strict, bound⟩
    · exact ⟨j+2, by omega, hit⟩
    · have lower : N-b ≤ s.w (j+2) := by omega
      obtain ⟨k, later, eq⟩ := ih (N-s.w (j+2)) (by omega) (j+1)
        lo' hi' lower strict bound rfl
      exact ⟨k, by omega, eq⟩

/-- A sufficiently distant target satisfying the stated numerical bounds
is visited exactly, after the chosen starting epoch. -/
theorem reaches (a : Bounds s N b D) {start : Nat}
    (before : s.n start < N-b+D) :
    ∃ k, start < k ∧ s.w k = N := by
  obtain ⟨j, later, _, _, lo, _, hi, lo', _, hi', ratio⟩ := enter a before
  obtain ⟨k, hk, eq⟩ := cross a j lo hi (by omega) hi' ratio
  exact ⟨k, by omega, eq⟩

end TenMachines.Crossing
