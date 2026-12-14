import BinaryTM

/-!
R. Gutin, 14 December 2026.

Explicit bounds for the executable two-ray machine semantics used by the
published NF-family releases. These are kernel proofs about all time bounds,
not sampled simulations. They do not assert that the containing theorem has
already been translated to an object-language proof in EFA.
-/
namespace NumericalBounds
open NFCS.Binary

/-- A bound on both finite binary rays, independent of the state number. -/
def RaysBelow (c : Config) (B : Nat) : Prop := c.left < B ∧ c.right < B

theorem step_rays (M : Table) (c : Config) {B : Nat}
    (h : RaysBelow c B) : RaysBelow (step M c) (4 * B) := by
  have hb : 0 < B := by have := h.1; omega
  have hleft := h.1
  have hright := h.2
  unfold step
  split
  · generalize M.fetch c.q (c.right % 2) = i
    have hw : i.write.toNat ≤ 1 := by cases i.write <;> decide
    have hm : c.left % 2 < 2 := Nat.mod_lt _ (by decide)
    have hd : 2 * (c.right / 2) ≤ c.right := Nat.mul_div_le _ _
    have hl : c.left / 2 ≤ c.left := Nat.div_le_self _ _
    have hr : c.right / 2 ≤ c.right := Nat.div_le_self _ _
    cases e : i.move <;> simp only [e, RaysBelow] <;> constructor <;> omega
  · exact ⟨by have := h.1; omega, by have := h.2; omega⟩

theorem run_rays (M : Table) (n : Nat) (c : Config) {B : Nat}
    (h : RaysBelow c B) : RaysBelow (run M n c) (4 ^ n * B) := by
  induction n generalizing c B with
  | zero => simpa [run] using h
  | succ n ih =>
    have hh := ih (step M c) (step_rays M c h)
    simpa [run, Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hh

/-- Every ray in the first `n` blank-tape moves is below `4^n`. -/
theorem blank_rays (M : Table) (n : Nat) :
    RaysBelow (run M n ⟨0, 0, 0⟩) (4 ^ n) := by
  simpa using run_rays M n ⟨0, 0, 0⟩ (B := 1) ⟨by decide, by decide⟩

/-- Test survival through the supplied bound; halt is absorbing. -/
def survives (M : Table) (b : Nat) : Bool :=
  (run M b ⟨0, 0, 0⟩).q != M.states

theorem survives_iff (M : Table) (b : Nat) : survives M b = true ↔
    (run M b ⟨0, 0, 0⟩).q ≠ M.states := by simp [survives]

theorem survival_prefix (M : Table) {b t : Nat} (ht : t ≤ b)
    (h : survives M b = true) : survives M t = true := by
  rw [survives_iff] at h ⊢
  intro hh
  apply h
  have e : b = t + (b-t) := (Nat.add_sub_of_le ht).symm
  rw [e, run_add, run_from_halt M (run M t ⟨0,0,0⟩) hh]
  exact hh

/-- Exactly two transitions per working state, with no target beyond halt. -/
def WellFormed (M : Table) : Prop :=
  M.rows.size = 2 * M.states ∧ validRows M = true

/-- The ordinary runtime upper-bound assertion, at one fixed state count. -/
def UpperBound (k b : Nat) : Prop :=
  ∀ M : Table, M.states = k → WellFormed M →
    Halts M ⟨0,0,0⟩ → (run M b ⟨0,0,0⟩).q = M.states

/-- The deterministic finite-prefix step in the numerical-independence proof. -/
theorem upper_bound_survival (M : Table) (b : Nat)
    (wellFormed : WellFormed M)
    (bound : UpperBound M.states b) (surviving : survives M b = true) :
    ¬ Halts M ⟨0,0,0⟩ := by
  intro halt
  exact (survives_iff M b).mp surviving (bound M rfl wellFormed halt)

#print axioms blank_rays
#print axioms survival_prefix
#print axioms upper_bound_survival
end NumericalBounds
