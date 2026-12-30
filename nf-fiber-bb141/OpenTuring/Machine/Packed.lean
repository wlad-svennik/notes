module
public import OpenTuring.Machine.PartialRun
public import OpenTuring.Machine.Packed.Format
@[expose] public section

open OpenTuring

namespace OpenTuring.Machine.Packed

/-- Each natural encodes one side of the tape, with the closest bit least
significant. The scanned cell is the least significant bit of `right`. -/
structure Configuration where
  state : Nat
  left : Nat
  right : Nat
  deriving DecidableEq, Repr

def blank : Configuration := ⟨0, 0, 0⟩

/-- Each working state has two rows, in false then true read order. -/
structure Machine (format : RowFormat) where
  workingStates : Nat
  table : Table format

abbrev StandardMachine := Machine RowFormat.standard

/-- Use an already packed numeral as a literal transition table. -/
def Machine.ofLiteral (format : RowFormat) (workingStates bits : Nat) : Machine format :=
  ⟨workingStates, ⟨bits⟩⟩

variable {format : RowFormat}

def Machine.rowCode (m : Machine format) (state : Fin m.workingStates) (read : Bool) : Nat :=
  m.table.lookup (2 * state.val + read.toNat)

def Machine.row? (m : Machine format) (state : Nat) (read : Bool) : Option Row :=
  if active : state < m.workingStates then
    some (RowFormat.decode (m.rowCode ⟨state, active⟩ read))
  else none

def step (m : Machine format) (c : Configuration) : Option Configuration :=
  if m.workingStates ≤ c.state then none else
    let row := m.table.lookup (2 * c.state + c.right % 2)
    let written := row / 2 % 2
    let next := row / 4
    let tail := c.right / 2
    if row % 2 = 1 then
      some ⟨next, 2 * c.left + written, tail⟩
    else
      some ⟨next, c.left / 2, 4 * tail + 2 * written + c.left % 2⟩

/-- A successful run in the smaller table is preserved by a table that
agrees at every state read during that run. The final state may lie outside
the smaller table. -/
theorem run_extend {small : Machine format} {largeFormat : RowFormat} {large : Machine largeFormat}
    (stateBound : small.workingStates ≤ large.workingStates)
    (sameRows : ∀ (q : Nat) (active : q < small.workingStates) (b : Bool),
      large.rowCode ⟨q, Nat.lt_of_lt_of_le active stateBound⟩ b = small.rowCode ⟨q, active⟩ b)
    {n : Nat} {c d : Configuration} (h : OpenTuring.PartialRun.advance (OpenTuring.Machine.Packed.step small) c n = some d) :
    OpenTuring.PartialRun.advance (OpenTuring.Machine.Packed.step large) c n = some d := by
  apply OpenTuring.PartialRun.advance_preserves id ?_ h
  intro c d moved
  have hValid : c.state < small.workingStates := by
    by_cases hq : small.workingStates ≤ c.state
    · simp [step, hq] at moved
    · omega
  have hqSmall : ¬small.workingStates ≤ c.state := by omega
  have hqLarge : ¬large.workingStates ≤ c.state := by omega
  have row : large.table.lookup (2 * c.state + c.right % 2) =
      small.table.lookup (2 * c.state + c.right % 2) := by
    rcases Nat.mod_two_eq_zero_or_one c.right with parity | parity
    · simpa only [Machine.rowCode, parity, Bool.toNat_false] using sameRows c.state hValid false
    · simpa only [Machine.rowCode, parity, Bool.toNat_true] using sameRows c.state hValid true
  simpa only [step, hqSmall, hqLarge, ↓reduceIte, row, id_eq] using moved

end OpenTuring.Machine.Packed
