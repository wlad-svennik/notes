module
public import OpenTuring.Machine.Packed
public import OpenTuring.Machine.Simulation

/-!
An OpenTuring simulation for a single-row contraction in the register engine.
The input and output tables are separate literals. No assumption about the
unbounded behaviour of either one occurs in the certificate.
-/

@[expose] public section
namespace TenMachines
open OpenTuring.Machine.Packed OpenTuring.PartialRun
open OpenTuring.Machine.Simulation

abbrev TM := Machine ⟨8⟩
def Stops (m : TM) : Prop := Halts (step m) blank
def valid (x : Configuration) : Prop := x.state = 5 → x.left % 2 = 0
def matchAt (x y : Configuration) : Prop := x = y ∧ valid x

/-- Codes are 4 * target + 2 * written + [move right]. -/
structure Certificate (slow fast : TM) : Prop where
  size : fast.workingStates = slow.workingStates
  large : 32 < slow.workingStates
  entry : ∀ i : Fin (2 * fast.workingStates),
    fast.table.lookup i.val / 4 = 5 → fast.table.lookup i.val % 4 = 1
  other : ∀ i : Fin (2 * fast.workingStates),
    i.val ≠ 11 → fast.table.lookup i.val = slow.table.lookup i.val
  self : slow.table.lookup 11 = 22
  turn : slow.table.lookup 10 = 129
  exit : slow.table.lookup 65 = 10
  shortcut : fast.table.lookup 11 = 10

variable {slow fast : TM}

theorem inactive (m : TM) (c : Configuration) :
    step m c = none ↔ m.workingStates ≤ c.state := by
  unfold step
  split
  · simp_all
  · rename_i h; simp only [h, iff_false]; split <;> simp

private theorem preserves (h : Certificate slow fast)
    {x y : Configuration} (f : step fast x = some y) : valid y := by
  have live : x.state < fast.workingStates := by
    apply Nat.gt_of_not_le
    intro h'
    rw [(inactive fast x).mpr (by omega)] at f
    contradiction
  let i : Fin (2 * fast.workingStates) := ⟨2*x.state + x.right%2, by omega⟩
  have guard := h.entry i
  dsimp [i] at guard
  unfold step at f
  rw [ite_eq_right (Nat.not_le.mpr live)] at f
  dsimp only at f
  split at f <;> cases f <;> simp only [valid] <;> omega

/-- At a valid visit to (5,1) the left cell is zero. Two extra steps of
the original revisit the same tape and head, in state 32. -/
private theorem old_three (h : Certificate slow fast)
    (l r : Nat) (hl : l % 2 = 0) (hr : r % 2 = 1) :
    advance (step slow) ⟨5,l,r⟩ 3 = step fast ⟨5,l,r⟩ := by
  have s5 : ¬ slow.workingStates ≤ 5 := by have := h.large; omega
  have f5 : ¬ fast.workingStates ≤ 5 := by rw [h.size]; exact s5
  have s32 := Nat.not_le.mpr h.large
  have back : step slow ⟨5,l,r⟩ = some ⟨5,l/2,4*(r/2)+2⟩ := by
    simp only [step, s5, ↓reduceIte, hr, show 2 * 5 + 1 = 11 from rfl, h.self, hl]
    rfl
  have forth : step slow ⟨5,l/2,4*(r/2)+2⟩ = some ⟨32,l,r⟩ := by
    have bit : (4*(r/2)+2)%2 = 0 := by omega
    simp only [step, s5, ↓reduceIte, bit, show 2 * 5 + 0 = 10 from rfl, h.turn]
    change some (Configuration.mk 32 (2*(l/2)+0) ((4*(r/2)+2)/2)) = some ⟨32,l,r⟩
    congr 2 <;> omega
  have last : step slow ⟨32,l,r⟩ = step fast ⟨5,l,r⟩ := by
    simp only [step, s32, f5, ↓reduceIte, hr, show 2 * 32 + 1 = 65 from rfl,
      show 2 * 5 + 1 = 11 from rfl, h.exit, h.shortcut]
  rw [advance_succ_left, back, Option.bind_some, advance_succ_left,
    forth, Option.bind_some, advance_succ_left, last]
  simp

theorem one_or_three (h : Certificate slow fast)
    {x y : Configuration} (ok : valid x) (f : step fast x = some y) :
    advance (step slow) x 1 = some y ∨ advance (step slow) x 3 = some y := by
  have live : x.state < fast.workingStates := by
    apply Nat.gt_of_not_le
    intro h'
    rw [(inactive fast x).mpr (by omega)] at f
    contradiction
  by_cases at11 : 2*x.state+x.right%2 = 11
  · right
    have st : x.state = 5 := by omega
    have parity : x.right%2 = 1 := by omega
    have zero := ok st
    cases x with
    | mk q l r =>
      change q = 5 at st
      subst q
      exact (old_three h l r zero parity).trans f
  · left
    have same := h.other ⟨_, show 2*x.state+x.right%2 < 2*fast.workingStates by omega⟩ at11
    have eq : step fast x = step slow x := by
      simp only [step, h.size, same]
    simpa [advance_succ_left] using eq.symm.trans f

theorem simulation (h : Certificate slow fast) :
    SegmentSimulation (step fast) (step slow) matchAt where
  halt := by
    rintro x _ ⟨rfl, _⟩ stop
    exact ⟨0, x, rfl, (inactive slow x).mpr (h.size ▸ (inactive fast x).mp stop)⟩
  advance := by
    rintro x y _ ⟨rfl, ok⟩ f
    have good : matchAt y y := ⟨rfl, preserves h f⟩
    rcases one_or_three h ok f with a | b
    · exact ⟨1, y, by decide, a, good⟩
    · exact ⟨3, y, by decide, b, good⟩

theorem halting_iff (h : Certificate slow fast) : Stops fast ↔ Stops slow :=
  ((simulation h).halts_iff (show matchAt blank blank from ⟨rfl, by simp [valid, blank]⟩)).symm

end TenMachines
