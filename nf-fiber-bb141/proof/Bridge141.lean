import Exact141
import Position141
import Published

namespace CS141
open OpenTuring.Machine.Packed OpenTuring.PartialRun
open TenMachines
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def project (s : Boot.Ray) : Configuration := ⟨s.q, s.left, s.right⟩

/-- Published puts the write bit first. In OpenTuring that bit stores
    the direction. Check both encodings for every row of these literals. -/
theorem rows : ∀ i : Fin 282,
    let x := (Published.machine.2 / (2^(10*i.val))) % 1024
    let y := machine.table.lookup i.val
    y / 4 = x / 4 ∧ y / 2 % 2 = x % 2 ∧ y % 2 = x / 2 % 2 ∧ x / 4 ≤ 141 := by
  decide +kernel

theorem one (s : Boot.Ray) (h : s.q ≤ 141) :
    (step machine (project s)).getD (project s) =
      project (Published.step Published.machine s) ∧
    (Published.step Published.machine s).q ≤ 141 := by
  have size : machine.workingStates = 141 := rfl
  have count : Published.machine.1 = 141 := rfl
  by_cases done : s.q = 141
  · simp [step, project, Published.step, size, count, done]
  have live : ¬ 141 ≤ s.q := by omega
  have e := rows ⟨2*s.q+s.right%2, by omega⟩
  dsimp only at e
  obtain ⟨dest, write, move, bound⟩ := e
  simp only [step, project, Published.step, size, count, live, done,
    ↓reduceIte, dest, write, move]
  split <;> simp only [Option.getD_some, Configuration.mk.injEq, bound, and_true,
    true_and] <;> omega

theorem same_run (n : Nat) (s : Boot.Ray) (h : s.q ≤ 141) :
    freeze (step machine) n (project s) =
      project (Published.run Published.machine n s) ∧
    (Published.run Published.machine n s).q ≤ 141 := by
  induction n generalizing s with
  | zero => exact ⟨rfl, h⟩
  | succ n ih =>
    obtain ⟨edge,bound⟩ := one s h
    rw [freeze, edge, Published.run]
    exact ih _ bound

theorem equivalent : Stops machine ↔ Published.Halts Published.machine := by
  let start : Boot.Ray := ⟨0,0,0,0⟩
  change Halts (step machine) (project start) ↔
    ∃ n, (Published.run Published.machine n start).q = 141
  rw [halts_iff_freeze]
  apply exists_congr
  intro n
  obtain ⟨eq,bound⟩ := same_run n start (by decide)
  rw [eq,inactive]
  change 141 ≤ (Published.run Published.machine n start).q ↔ _
  omega

theorem from_checkpoint :
    Halts (step machine) checkpoint ↔ Published.Halts Published.machine :=
  (halts_iff_of_advance startup).symm.trans equivalent

theorem verified :
    Exact machine 141 (include_str "machine.tm") ∧
    advance (step machine) blank 17548 = some checkpoint ∧
    advance locatedStep (located 17548 blank) 17548 =
      some (located (17548 - 10) checkpoint) ∧
    checkpoint = ⟨127, 549755813844 + 2^39 * padded 33 [0,8,3,1,0,0,10,0],
      1699 + 2^11 * 4⟩ ∧
    (Stops machine ↔ Published.Halts Published.machine) :=
  ⟨exact_text,startup,position,checkpoint_form,equivalent⟩

#print axioms rows
#print axioms same_run
#print axioms equivalent
#print axioms from_checkpoint
#print axioms verified
end CS141
