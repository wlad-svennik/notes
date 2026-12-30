module
public import OpenTuring.Machine.Packed
@[expose] public section

namespace OpenTuring.Machine.Packed

/-- Require exactly two active rows per working state, with no bits above
them. This checks numerical canonicality. Use `ofTransitions_sourceIdentity`
to additionally relate a packed numeral to a particular source table. -/
def Machine.ofCanonicalLiteral (format : RowFormat) (workingStates bits : Nat)
    (canonical : (Table.mk (format := format) bits).Canonical (2 * workingStates)) :
    {m : Machine format // m.table.Canonical (2 * m.workingStates)} :=
  ⟨Machine.ofLiteral format workingStates bits, canonical⟩

/-- The number of nonzero high bits is unbounded, so report their exact value. -/
structure LiteralOverflow where
  activeRows : Nat
  excess : Nat
  deriving DecidableEq, Repr

def Machine.checkLiteral (format : RowFormat) (workingStates bits : Nat) :
    Except LiteralOverflow {m : Machine format // m.table.Canonical (2 * m.workingStates)} :=
  if h : (Table.mk (format := format) bits).Canonical (2 * workingStates) then
    .ok (Machine.ofCanonicalLiteral format workingStates bits h)
  else .error ⟨2 * workingStates, bits / format.radix ^ (2 * workingStates)⟩

/-- Rows in literal table order, grouped by control state. -/
def transitionRows (states : List (Row × Row)) : List Row :=
  states.flatMap fun (z, o) => [z, o]

private theorem getRow (states : List (Row × Row)) (i : Nat) (h : i < states.length) (b : Bool) :
    (transitionRows states)[2 * i + b.toNat]? = some (if b then states[i].2 else states[i].1) := by
  induction states generalizing i with
  | nil => contradiction
  | cons head tail ih =>
    cases i with
    | zero => cases b <;> rfl
    | succ i =>
      have index : 2 * (i + 1) + b.toNat = (2 * i + b.toNat) + 2 := by omega
      simpa only [transitionRows, List.flatMap_cons, List.cons_append, List.nil_append, index,
        List.getElem?_cons_succ, List.getElem_cons_succ] using ih i (by simpa using h)

/-- One pair per working state, ordered by reading false then true. Targets
outside the working table are halting labels; every target must fit the row. -/
def Machine.ofTransitions (format : RowFormat) (states : List (Row × Row)) :
    Except RowFormat.PackRowsError (Machine format) :=
  (format.packRows (transitionRows states)).map fun table => ⟨states.length, table⟩

theorem Machine.ofTransitions_correct {format : RowFormat} {states : List (Row × Row)}
    {m : Machine format} (ok : Machine.ofTransitions format states = .ok m) :
    m.workingStates = states.length ∧ ∀ (i : Nat) (h : i < states.length) (b : Bool),
      m.row? i b = some (if b then states[i].2 else states[i].1) := by
  unfold Machine.ofTransitions at ok
  cases packed : format.packRows (transitionRows states) with
  | error e => simp [packed, Except.map] at ok
  | ok table =>
    simp [packed, Except.map] at ok
    subst m
    refine ⟨rfl, ?_⟩
    intro i h b
    obtain ⟨bound, val⟩ := List.getElem?_eq_some_iff.mp (getRow states i h b)
    have row := (format.decode_lookup_packRows _ packed _ bound).trans val
    simpa [Machine.row?, h, Machine.rowCode] using congrArg some row

theorem transitionRows_length (states : List (Row × Row)) :
    (transitionRows states).length = 2 * states.length := by
  induction states with
  | nil => rfl
  | cons head tail ih => simp [transitionRows, Nat.mul_succ, ← ih, Nat.add_comm, ← Nat.add_assoc]

/-- The source identity records the working boundary together with every ordered row. -/
def Machine.SourceIdentity {format : RowFormat} (m : Machine format)
    (states : List (Row × Row)) : Prop :=
  m.table.SourceIdentity (2 * m.workingStates) (transitionRows states)

theorem Machine.ofTransitions_sourceIdentity {format : RowFormat} {states : List (Row × Row)}
    {m : Machine format} (ok : Machine.ofTransitions format states = .ok m) :
    m.SourceIdentity states := by
  unfold Machine.ofTransitions at ok
  cases packed : format.packRows (transitionRows states) with
  | error e => simp [packed, Except.map] at ok
  | ok table =>
    simp [packed, Except.map] at ok
    subst m
    simpa [Machine.SourceIdentity, ← transitionRows_length states] using
      format.packRows_sourceIdentity (transitionRows states) packed

end OpenTuring.Machine.Packed
