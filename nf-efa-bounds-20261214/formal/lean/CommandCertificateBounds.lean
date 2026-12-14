import Compile133

/-!
Explicit finite derivation certificates extracted from the published command
semantics. This module is compiled, unchanged, against each release's own
Gate42 / Actions133 / Compile133 modules.

The size bound counts proof-tree nodes, not the magnitudes of the natural
numbers written at its leaves. Those and the physical-time/command-count
comparison are separate obligations for the EFA numerical theorem.
-/
namespace CommandCertificateBounds
open CountUp (E)
open Ranked133

/-- A finite ordinary derivation tree for the exact release's emitted calculus. -/
inductive Derivation : Nat → Type
| seed : Derivation 0
| row (a b c n : Nat) (positive : 0 < c)
    (member : n ∈ Gate42.kept a b c) : Derivation n
| det {a b : Nat} : Derivation (E a b) → Derivation a → Derivation b

def Derivation.nodes {n : Nat} : Derivation n → Nat
| .seed => 1
| .row _ _ _ _ _ _ => 1
| .det p q => p.nodes + q.nodes + 1

theorem Derivation.sound {n : Nat} (d : Derivation n) : Gate42.Generated n := by
  induction d with
  | seed => exact .zero
  | row a b c n positive member => exact .row a b c n positive member
  | det _ _ hp hq => exact .det hp hq

/-- Existence of a concrete derivation, with the indicated node budget. -/
def Small (n budget : Nat) : Prop := ∃ d : Derivation n, d.nodes ≤ budget

/-- Runtime headers are annotations, never additional inference rules. -/
inductive BoundedSafe (budget : Nat) : Nat → Prop
| old {n : Nat} : Small n budget → BoundedSafe budget n
| header {n : Nat} : BoundedSafe budget n → BoundedSafe budget (E 0 n)

theorem Small.mono {n a b : Nat} (h : Small n a) (le : a ≤ b) : Small n b := by
  obtain ⟨d, hd⟩ := h
  exact ⟨d, Nat.le_trans hd le⟩

theorem BoundedSafe.mono {n a b : Nat} (h : BoundedSafe a n) (le : a ≤ b) :
    BoundedSafe b n := by
  induction h with
  | old h => exact .old (h.mono le)
  | header _ ih => exact .header ih

theorem BoundedSafe.even {n budget : Nat} (h : BoundedSafe budget n)
    (even : n % 2 = 0) : Small n budget := by
  cases h with
  | old h => exact h
  | @header n h =>
    have odd := (Cascade.unE 0 n).2.2
    omega

theorem BoundedSafe.apply {a b budget : Nat}
    (imp : BoundedSafe budget (E a b)) (ant : BoundedSafe budget a) :
    BoundedSafe (2 * budget + 1) b := by
  generalize eq : E a b = n at imp
  cases imp with
  | old hp =>
    rw [← eq] at hp
    obtain ⟨p, hp⟩ := hp
    obtain ⟨q, hq⟩ := ant.even (Ranked133.shape (Ranked133.horn p.sound)).1
    exact .old ⟨.det p q, by simp only [Derivation.nodes]; omega⟩
  | @header n h =>
    have hb := (Cascade.unE a b).2.1
    rw [eq, (Cascade.unE 0 n).2.1] at hb
    exact hb ▸ h.mono (by omega)

/-- Every live proof-bearing slot has a derivation within the same node budget. -/
def BoundedGood (budget : Nat) (m : M) : Prop :=
  BoundedSafe budget m.t ∧ BoundedSafe budget m.h ∧
    ∀ x ∈ m.s, BoundedSafe budget x

theorem BoundedGood.mono {m : M} {a b : Nat} (g : BoundedGood a m)
    (le : a ≤ b) : BoundedGood b m :=
  ⟨g.1.mono le, g.2.1.mono le, fun x hx => (g.2.2 x hx).mono le⟩

theorem zero_safe {budget : Nat} (one : 1 ≤ budget) : BoundedSafe budget 0 :=
  .old ⟨.seed, one⟩

theorem feed_safe {budget t : Nat} {l : List Nat} (one : 1 ≤ budget)
    (top : BoundedSafe budget t) (stack : ∀ x ∈ l, BoundedSafe budget x) :
    BoundedGood budget (feed t l) := by
  cases l with
  | nil => exact ⟨top, zero_safe one, by simp [feed]⟩
  | cons x xs =>
    exact ⟨top, stack x List.mem_cons_self,
      fun y hy => stack y (List.mem_cons_of_mem _ hy)⟩

/-- Every item emitted by a batch has a one-node row certificate. -/
theorem gen_small (h u k n : Nat) (member : n ∈ gen h u k) : Small n 1 := by
  induction k generalizing h with
  | zero =>
    exact ⟨.row 0 u (h+1) n (Nat.zero_lt_succ _) member, Nat.le_refl 1⟩
  | succ k ih =>
    rw [gen] at member
    rcases List.mem_append.mp member with left | right
    · exact ih _ left
    · exact ⟨.row (k+1) u (h+1) n (Nat.zero_lt_succ _) right, by exact Nat.le_refl _⟩

/-- The only operation that increases proof-tree size is a successful comparison. -/
def comparisonCount : Word → Nat
| [] => 0
| .mode _ :: rest => comparisonCount rest + 1
| _ :: rest => comparisonCount rest

def nextBudget (budget : Nat) : Cmd → Nat
| .mode _ => 2 * budget + 1
| _ => budget

/-- Quantitative preservation through the exact published command transition. -/
theorem good_step {m : M} {budget : Nat} (one : 1 ≤ budget)
    (g : BoundedGood budget m) (cmd : Cmd) :
    BoundedGood (nextBudget budget cmd) (step m cmd) := by
  obtain ⟨top, cache, stk⟩ := g
  cases cmd with
  | man d => exact feed_safe one top stk
  | mode d =>
    rw [step]
    apply feed_safe (by simp [nextBudget])
    · split
      · rename_i eq
        rw [eq] at cache
        exact cache.apply top
      · exact zero_safe (by simp [nextBudget])
    · intro x hx
      exact (stk x hx).mono (by simp only [nextBudget]; omega)
  | ax d k =>
    rw [step]
    apply feed_safe one (zero_safe one)
    intro x hx
    rcases List.mem_append.mp hx with emitted | previous
    · exact .old ((gen_small _ _ _ _ emitted).mono one)
    · rcases List.mem_cons.mp previous with rfl | previous
      · exact .header cache
      rcases List.mem_cons.mp previous with rfl | previous
      · exact top
      · exact stk x previous

/-- Closed form for iterated doubling and addition of one. -/
def bound (budget comparisons : Nat) := (budget + 1) * 2 ^ comparisons - 1

theorem bound_zero (budget : Nat) : bound budget 0 = budget := by
  simp [bound]

theorem bound_one (budget : Nat) (one : 1 ≤ budget) (n : Nat) :
    1 ≤ bound budget n := by
  have hp : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
  have hm : budget + 1 ≤ (budget + 1) * 2 ^ n := by
    exact Nat.le_mul_of_pos_right _ (by omega)
  unfold bound
  omega

theorem bound_succ (budget n : Nat) :
    bound budget (n+1) = bound (2*budget+1) n := by
  simp only [bound, Nat.pow_succ]
  congr 1
  simp only [Nat.add_mul, Nat.one_mul, Nat.mul_assoc, Nat.mul_comm]
  omega

/-- Exact command-list extraction with an elementary node bound. -/
theorem good_run {m : M} {budget : Nat} (one : 1 ≤ budget)
    (g : BoundedGood budget m) (word : Word) :
    BoundedGood (bound budget (comparisonCount word)) (run m word) := by
  induction word generalizing m budget with
  | nil => simpa only [comparisonCount, run, bound_zero] using g
  | cons cmd rest ih =>
    have gs := good_step one g cmd
    cases cmd with
    | man d => exact ih one gs
    | ax d k => exact ih one gs
    | mode d =>
      simpa only [comparisonCount, run, bound_succ] using
        ih (budget := 2*budget+1) (by omega) gs

/-- The empty ordinary epoch starts with one-node seed certificates. -/
theorem initial_good : BoundedGood 1 initial :=
  ⟨zero_safe (by decide), zero_safe (by decide), by simp [initial]⟩

theorem comparisonCount_le (word : Word) : comparisonCount word ≤ word.length := by
  induction word with
  | nil => exact Nat.le_refl _
  | cons cmd rest ih => cases cmd <;> simp [comparisonCount] <;> omega

/-- An observed even 2 has an actual proof tree; wrappers cannot be mistaken for proofs. -/
theorem observed_two (word : Word) (hit : (run initial word).h = 2) :
    ∃ d : Derivation 2, d.nodes ≤ 2 ^ (comparisonCount word + 1) - 1 := by
  have safe := (good_run (by decide) initial_good word).2.1
  rw [hit] at safe
  obtain ⟨d, hd⟩ := safe.even (by decide)
  refine ⟨d, ?_⟩
  simpa [bound, Nat.pow_succ, Nat.mul_comm] using hd

/-- The preserved input parameter does not change the seed proof budget. -/
theorem parameter_seed_good (p : Nat) : BoundedGood 1 ⟨0, [], 0, p⟩ :=
  ⟨zero_safe (by decide), zero_safe (by decide), by simp⟩

theorem bound_mono_right (budget : Nat) {a b : Nat} (le : a ≤ b) :
    bound budget a ≤ bound budget b := by
  exact Nat.sub_le_sub_right
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) le)) 1

/-- The actual Hit predicate exposes a bounded certificate before the detector. -/
theorem hit_certificate {m : M} {budget : Nat} (one : 1 ≤ budget)
    (g : BoundedGood budget m) (word : Word) (hit : Hit m word) :
    ∃ d : Derivation 2, d.nodes ≤ bound budget word.length := by
  obtain ⟨pre, suffix, digit, whole, detected⟩ := hit
  have safe := (good_run one g pre).2.1
  rw [detected] at safe
  obtain ⟨d, hd⟩ := safe.even (by decide)
  have pre_le : pre.length ≤ word.length := by
    rw [whole, List.length_append, List.length_cons]
    omega
  exact ⟨d, Nat.le_trans hd
    (bound_mono_right budget (Nat.le_trans (comparisonCount_le pre) pre_le))⟩

/-- Every detected target in an ordinary epoch has a singly exponential tree. -/
theorem epoch_hit_certificate (p : Nat) (word : Word)
    (hit : Hit ⟨0, [], 0, p⟩ word) :
    ∃ d : Derivation 2, d.nodes ≤ 2 ^ (word.length + 1) - 1 := by
  obtain ⟨d, hd⟩ := hit_certificate (by decide) (parameter_seed_good p) word hit
  exact ⟨d, by simpa [bound, Nat.pow_succ, Nat.mul_comm] using hd⟩

#print axioms good_step
#print axioms good_run
#print axioms observed_two
#print axioms hit_certificate
#print axioms epoch_hit_certificate
end CommandCertificateBounds
