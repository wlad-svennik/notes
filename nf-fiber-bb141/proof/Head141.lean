import Bridge141
import Position141

namespace CS141
open OpenTuring.Machine.Packed OpenTuring.PartialRun
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Recover the signed coordinate used by Published. -/
def decode (s : Configuration) : Boot.Ray :=
  ⟨s.state % 256, ((s.state / 256 : Nat) : Int) - 17548, s.left, s.right⟩

private theorem unpack (c : Configuration) (h : c.state ≤ 141) (p : Nat) :
    decode (located p c) =
      (⟨c.state, (p : Int) - 17548, c.left, c.right⟩ : Boot.Ray) := by
  have rem : (256 * p + c.state) % 256 = c.state := by omega
  have div : (256 * p + c.state) / 256 = p := by omega
  simp only [decode, located, rem, div]

private theorem direction (s : Boot.Ray) (live : s.q < 141) :
    (Published.step Published.machine s).head =
      if machine.table.lookup (2*s.q+s.right%2) % 2 = 1
      then s.head + 1 else s.head - 1 := by
  have count : Published.machine.1 = 141 := rfl
  have e := rows ⟨2*s.q+s.right%2, by omega⟩
  have diff : ¬ s.q = 141 := by omega
  dsimp only at e
  simp only [Published.step,count,diff,↓reduceIte,e.2.2.1]
  split <;> rfl

theorem located_one {s t : Configuration} (h : (decode s).q ≤ 141)
    (moved : locatedStep s = some t) :
    Published.step Published.machine (decode s) = decode t ∧ (decode t).q ≤ 141 := by
  obtain ⟨eq,bound⟩ := one (decode s) h
  change (do
    let c' ← step machine (project (decode s))
    let row := machine.table.lookup (2 * (decode s).q + (decode s).right % 2)
    if row % 2 = 1 then
      return located (s.state / 256 + 1) c'
    else if s.state / 256 = 0 then none
    else return located (s.state / 256 - 1) c') = some t at moved
  cases transition : step machine (project (decode s)) with
  | none => rw [transition] at moved; contradiction
  | some c =>
    have lt : (decode s).q < 141 := by
      apply Decidable.byContradiction
      intro e
      have z := (TenMachines.inactive machine (project (decode s))).mpr
        (show 141 ≤ (decode s).q from Nat.le_of_not_lt e)
      rw [z] at transition
      contradiction
    rw [transition] at eq moved
    change c = _ at eq
    rw [eq] at moved
    have head := direction (decode s) lt
    have limit : (project (Published.step Published.machine (decode s))).state ≤ 141 := bound
    split at head
    · rename_i right
      simp only [right, ↓reduceIte] at moved
      have same := Option.some.inj moved
      rw [← same,unpack _ limit]

      have pos : ((s.state / 256 + 1 : Nat) : Int) - 17548 =
          (Published.step Published.machine (decode s)).head := by
        rw [head]
        simp only [decode]
        omega
      rw [pos]
      exact ⟨rfl,bound⟩
    · rename_i left
      simp only [left, ↓reduceIte] at moved
      split at moved
      · contradiction
      · rename_i nz
        have same := Option.some.inj moved
        rw [← same,unpack _ limit]
        have pos : ((s.state / 256 - 1 : Nat) : Int) - 17548 =
            (Published.step Published.machine (decode s)).head := by
          rw [head]
          simp only [decode]
          omega
        rw [pos]
        exact ⟨rfl,bound⟩

theorem located_run {n : Nat} {s t : Configuration} (h : (decode s).q ≤ 141)
    (ran : advance locatedStep s n = some t) :
    Published.run Published.machine n (decode s) = decode t := by
  induction n generalizing s with
  | zero =>
    have eq := Option.some.inj ran
    rw [eq]
    rfl
  | succ n ih =>
    rw [advance_succ_left] at ran
    cases e : locatedStep s with
    | none => rw [e] at ran; contradiction
    | some d =>
      obtain ⟨matchStep,bound⟩ := located_one h e
      rw [e] at ran
      rw [Published.run,matchStep]
      exact ih bound ran

theorem signed_startup :
    Published.run Published.machine 17548 ⟨0,0,0,0⟩ =
      ⟨127,-10,1946902071346348872452778483515348,9891⟩ := by
  have start : decode (located 17548 blank) = ⟨0,0,0,0⟩ := by decide +kernel
  have finish : decode (located (17548 - 10) checkpoint) =
      ⟨127,-10,1946902071346348872452778483515348,9891⟩ := by decide +kernel
  rw [← start, ← finish]
  exact located_run (by decide +kernel) position

#print axioms signed_startup
end CS141
