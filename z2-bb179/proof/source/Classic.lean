import Published
import BinaryTM
import Lean.Elab.Term

-- A second reading of the file using the upstream NFCS.Binary parser.
namespace NFCS.Binary
open Lean Meta Elab Term

/-- Read every line as a current state, a read bit, a write bit, a direction
and a target. Accept exactly two ordered rows for each numbered working state. -/
elab "classicTable% " input:term : term => do
  let raw ← whnf (← elabTerm input (some (Lean.mkConst ``String)))
  let .lit (.strVal body) := raw | throwError "Expected a literal machine file"
  unless body.endsWith "\n" do throwError "Missing final newline"
  let lines := (body.splitOn "\n").dropLast
  unless lines.length % 2 == 0 do throwError "Missing a transition"
  let mut rows : Array Lean.Expr := #[]
  for line in lines do
    let [state,bit,write,direction,next] := line.splitOn " " | throwError "Expected five columns"
    unless state.toNat? == some (rows.size/2) && bit.toNat? == some (rows.size%2) do
      throwError "Missing, repeated, or out-of-order state/bit"
    let b ← match write with
      | "0" => pure false
      | "1" => pure true
      | _ => throwError "Invalid write symbol"
    let dir ← match direction with
      | "L" => pure (Lean.mkConst ``Move.left)
      | "R" => pure (Lean.mkConst ``Move.right)
      | _ => throwError "Invalid head direction"
    let some n := next.toNat? | throwError "Invalid target"
    unless n ≤ lines.length/2 do throwError "State lies beyond the halt label"
    rows := rows.push (mkApp3 (Lean.mkConst ``Instr.mk) (toExpr b) dir (toExpr n))
  return mkApp (Lean.mkConst ``Table.mk) (← mkArrayLit (Lean.mkConst ``Instr) rows.toList)


set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def compact : Table := classicTable% (include_str "machine.tm")
theorem count : compact.states = 179 := rfl
theorem states_eq : compact.states = Published.machine.1 := rfl
theorem valid : validRows compact = true := by decide +kernel
theorem single_stop : haltEdges compact = 1 := by decide +kernel

private def paths : Array (List Bool) := #[[],[false,false,false,false,false,false,true,false,false,false,true,true,false,false,false,false],[false,false,false,false,false],[false,false,false,false,false,false,false,false],[false,false,false,false,false,false],[false,false,false,false,false,false,true],[false,false,false,false,false,false,false],[false,false,false],[false,false],[false,false,false,false,false,false,true,false,false,false,true,true,false,false,false,true,false],[false,false,false,false,false,false,true,false,false,false,true,true,true,false,true,false,false,false,false,false],[false,false,false,false,false,false,true,false,false,false,true,true,true,false,true,false,false,false,false],[false,false,false,false,false,false,true,false,false,false,true,true,true,false,true,false,false,false],[false,false,false,false,false,false,true,false,false,false,true,true,false,true,true,false,true,false,false,true],[false,false,false,false,false,false,true,false,false,false,true,true,true,false,true,true,false,false,false],[false,false,false,false,false,false,true,false,false,false,true,true,true,false,true,true,false,false],[true,false,false,false,false,false,false],[true,false,false,false,false,false],[true,false,false,false,false],[true,false,false,false],[true,false,false],[true,false],[true],[false,false,false,false,false,false,true,false,false,false,true,true,true,false,true,true,true,true,false],[false,false,false,false,false,false,true,false,false,false,true,true,true,false,true,true,true,true],[false,false,false,false,false,false,false,false,false,false,true],[false,false,false,false,false,false,false,false,false],[false,false,false,false,false,false,false,false,false,false],[false,false,false,false,false,false,true,false,false,true],[false,false,false,false,false,false,true,false,false,true,false],[false,false,false,false,false,false,true,false,false,true,false,false],[false,false,false,false,false,false,true,false,false],[false,false,false,false,false,false,true,false],[false,false,false,false,false,false,true,false,false,false,true,true,false,true,true,false,true,true,true],[false,false,false,false,false,false,true,false,false,false,true,true,true,true,true,false,false,false],[false,false,false,false,false,false,true,false,false,false,true,true,true,false,true,true,true,false,false],[false,false,false,false,false,false,true,false,false,false,true,true,true,true,true,false,true,false],[false,false,false,false,false,false,true,false,false,false,true,true,true,false,true,true,true,false,true],[false],[false,false,false,false,false,false,true,false,false,false,true,true,true,false,true,true,true,false],[false,false,false,false,false,false,true,false,false,false,true,true,true,false,false,true,false],[false,false,false,false,false,false,true,false,false,false,true,true,false,true,true,true,false,false,true],[false,false,false,false,false,false,true,false,false,false,true,true,true,false,false,false,false,false],[false,false,false,false,false,false,true,false,false,false,true,true,false,false,false,false,true,false],[false,false,false,false,false,false,true,false,false,false,true,true,false,false,false,false,true,false,true],[false,false,false,false,false,false,true,false,false,false],[false,false,false,false,false,false,true,false,false,false,true,true,false,false,false,false,true],[false,false,false,false],[false,false,false,false,false,false,true,false,false,false,true,true,true,false,false,false],[false,false,false,false,false,false,true,false,false,false,true,true,false,false,false,true],[false,false,false,false,false,false,true,false,false,false,true,true,false,true,true,false,true,false,false],[false,false,false,false,false,false,true,false,false,false,true,true,false,true,true,false,true,false],[false,false,false,false,false,false,true,false,false,false,true,true,true,false,true,false,false],[false,false,false,false,false,false,true,false,false,false,true,true,true,true,true,false,false,true],[false,false,false,false,false,false,true,false,false,false,true,true,true,true,true,false,false,true,false],[false,false,false,false,false,false,true,false,false,false,true,true,false,false,true,true],[false,false,false,false,false,false,true,false,false,false,true,true,true,true,true,false,false,true,false,true,false],[false,false,false,false,false,false,true,false,false,false,true,true,true,true,true,false,false,true,false,true],[false,false,false,false,false,false,true,false,false,false,true,true,true,true,true,false,false],[false,false,false,false,false,false,true,false,false,false,true,true,true,false,true,true,false],[false,false,false,false,false,false,true,false,false,false,true,true,false,true,true,false,true,true],[false,false,false,false,false,false,true,false,false,false,true,true,true,false,false,false,false],[false,false,false,false,false,false,true,false,false,false,true,true,false,true,true,true,false,false],[false,false,false,false,false,false,true,false,false,false,true,true,true,false,false,true,false,true,false],[false,false,false,false,false,false,true,false,false,false,true,true,false,true,true,false,true],[false,false,false,false,false,false,true,false,false,false,true],[false,false,false,false,false,false,true,false,false,false,true,true,true,false,true,false,false,true],[false,false,false,false,false,false,true,false,false,false,true,true,false,true,true,true,false,false,false,false],[false,false,false,false,false,false,true,false,false,false,true,true,false,true,true,true,false,false,false],[false,false,false,false,false,false,true,false,false,false,true,true,false,true,true,false],[false,false,false,false,false,false,true,false,false,false,true,true,false,true,true,true,true,false],[false,false,false,false,false,false,true,false,false,false,true,true,false,true,true,true,false,true],[false,false,false,false,false,false,true,false,false,false,true,true,false,true,true,true,false],[false,false,false,false,false,false,true,false,false,false,true,true,false,true,false,true,false,false,true,false,false,true],[false,false,false,false,false,false,true,false,false,false,true,true,false,true,false,false,false],[false,false,false,false,false,false,true,false,false,false,true,true,false,true,true,false,true,false,true],[false,false,false,false,false,false,true,false,false,false,true,true,true,false,false,true],[false,false,false,false,false,false,true,false,false,false,true,true,false,true,false,true],[false,false,false,false,false,false,true,false,false,false,true,true,false,true,false,false,false,true,false,false],[false,false,false,false,false,false,true,false,false,false,true,true,false,true,false,true,false,true,true],[false,false,false,false,false,false,true,false,false,false,true,true,false,true,false,false,false,false,false,false,true,false,true],[false,false,false,false,false,false,true,false,false,false,true,true,false,true,false,false,false,false,false,false,true,false],[false,false,false,false,false,false,true,false,false,false,true,true,false,true,false,false,false,false,true,true,false,false,true,true],[false,false,false,false,false,false,true,false,false,false,true,true,false,true,false,false,false,false,true,true,false,false,true],[false,false,false,false,false,false,true,false,false,false,true,true,false,true,false,false,false,false,false],[false,false,false,false,false,false,true,false,false,false,true,true,false,true,false,false,true,true],[false,false,false,false,false,false,true,false,false,false,true,true,false,true,false,false,true],[false,false,false,false,false,false,true,false,false,false,true,true,false,true,false],[false,false,false,false,false,false,true,false,false,false,true,true,false,true,false,false],[false,false,false,false,false,false,true,false,false,false,true,true,false,true,true,true,true],[false,false,false,false,false,false,true,false,false,false,true,true,false,true,false,false,false,false,true,true,false,false,false,false,true],[false,false,false,false,false,false,true,false,false,false,true,true,false,true,true,true],[false,false,false,false,false,false,true,false,false,false,true,true,true,false,true,false],[false,false,false,false,false,false,true,false,false,false,true,true,false,true,true,false,true,false,true,false],[false,false,false,false,false,false,true,false,false,false,true,true,false,true,false,false,true,true,false,true,true,false,false,false,false,false,false],[false,false,false,false,false,false,true,false,false,false,true,true,false,true,false,false,true,true,false,true,true,false,false,false,false,false],[false,false,false,false,false,false,true,false,false,false,true,true,false,true,false,false,false,false,true,true,false,false,false,false,false,true],[false,false,false,false,false,false,true,false,false,false,true,true,false,true,false,true,false,true],[false,false,false,false,false,false,true,false,false,false,true,true,false,true,false,true,false,false,false,true],[false,false,false,false,false,false,true,false,false,false,true,true,false,true,false,true,false,false,false],[false,false,false,false,false,false,true,false,false,false,true,true,false,true,false,false,false,true,false],[false,false,false,false,false,false,true,false,false,false,true,true,false,true,false,false,false,true],[false,false,false,false,false,false,true,false,false,false,true,true,false,true,false,true,false,false,true],[false,false,false,false,false,false,true,false,false,false,true,true,false,true,false,true,false,false],[false,false,false,false,false,false,true,false,false,false,true,true,false,true,false,true,false],[false,false,false,false,false,false,true,false,false,false,true,true,false,true,false,false,false,false,true,true,false,false,false,false,false,false],[false,false,false,false,false,false,true,false,false,false,true,true,false,true,false,false,false,false,true,true,false,false,false,false,false],[false,false,false,false,false,false,true,false,false,false,true,true,false,true,false,false,false,false,true,true,false,false,false,false],[false,false,false,false,false,false,true,false,false,false,true,true,false,true,false,false,false,false,true,true,false,false,false],[false,false,false,false,false,false,true,false,false,false,true,true,false,true,false,false,false,false,true,true,false,false],[false,false,false,false,false,false,true,false,false,false,true,true,false,true,false,false,false,false,true,true,false],[false,false,false,false,false,false,true,false,false,false,true,true,true,false,false],[false,false,false,false,false,false,true,false,false,false,true,true,false,false],[false,false,false,false,false,false,true,false,false,false,true,true,false,false,true],[false,false,false,false,false,false,true,false,false,false,true,true,true,false,true,true,true],[false,false,false,false,false,false,true,false,false,false,true,true,true,false,true,true],[false,false,false,false,false,false,true,false,false,false,true,true,true,false,true],[false,false,false,false,false,false,true,false,false,false,true,true,true,false,false,true,false,true,false,false,true],[false,false,false,false,false,false,true,false,false,false,true,true,true,false,false,true,false,true,false,false],[false,false,false,false,false,false,true,false,false,false,true,true,true,false,false,true,false,true],[false,false,false,false,false,false,true,false,false,false,true,true,false],[false,false,false,false,false,false,true,false,false,false,true,true,true,true,true,false,true],[false,false,false,false,false,false,true,false,false,false,true,true,true,true,true,false],[false,false,false,false,false,false,true,false,false,false,true,true,true,true,true],[false,false,false,false,false,false,true,false,false,false,true,true,true,true],[false,false,false,false,false,false,true,false,false,false,true,true,true,true,true,false,true,false,true],[false,false,false,false,false,false,true,false,false,false,true,true,false,false,false],[false,false,false,false,false,false,true,false,false,false,true,true],[false,false,false,false,false,false,true,false,false,false,true,true,true],[false,false,false,false,false,false,true,false,false,false,true,true,true,false],[false,false,false,false,false,false,true,false,false,false,true,true,false,true,false,false,false,false,true,true],[false,false,false,false,false,false,true,false,false,false,true,true,false,true,false,false,false,false,true],[false,false,false,false,false,false,true,false,false,false,true,true,false,true,false,true,false,false,true,false,false],[false,false,false,false,false,false,true,false,false,false,true,true,false,true,true,true,false,true,false],[false,false,false,false,false,false,true,false,false,false,true,true,false,true,false,false,false,false,false,false,true,false,true,false,true,true,true],[false,false,false,false,false,false,true,false,false,false,true,true,false,true,false,false,false,false,false,false,true,false,true,false,true,true],[false,false,false,false,false,false,true,false,false,false,true,true,false,true,false,false,false,false,false,false,true,false,true,false,true],[false,false,false,false,false,false,true,false,false,false,true,true,false,true,false,false,true,true,false,true,true,true,true,false],[false,false,false,false,false,false,true,false,false,false,true,true,false,true,false,true,false,false,true,false],[false,false,false,false,false,false,true,false,false,false,true,true,false,true,false,false,true,true,false,true,true,true,true],[false,false,false,false,false,false,true,false,false,false,true,true,false,true,false,false,false,false,false,false],[false,false,false,false,false,false,true,false,false,false,true,true,false,true,false,false,true,true,false,true,true,true],[false,false,false,false,false,false,true,false,false,false,true,true,false,true,false,false,true,true,false],[false,false,false,false,false,false,true,false,false,false,true,true,false,true,false,true,false,false,true,false,false,true,true,false,false,false,false,false],[false,false,false,false,false,false,true,false,false,false,true,true,false,true,false,true,false,false,true,false,false,true,true,false,false,false,false],[false,false,false,false,false,false,true,false,false,false,true,true,false,true,false,true,false,false,true,false,false,true,true,false,false,false],[false,false,false,false,false,false,true,false,false,false,true,true,false,true,false,true,false,false,true,false,false,true,true,false,false],[false,false,false,false,false,false,true,false,false,false,true,true,false,true,false,true,false,false,true,false,false,true,true,false],[false,false,false,false,false,false,true,false,false,false,true,true,false,true,false,true,false,false,true,false,false,true,true],[false,false,false,false,false,false,true,false,false,false,true,true,true,false,false,true,false,true,false,false,true,false,false,true,false,true,false,true],[false,false,false,false,false,false,true,false,false,false,true,true,true,false,false,true,false,true,false,false,true,false,false,true,false,true,false],[false,false,false,false,false,false,true,false,false,false,true,true,true,false,false,true,false,true,false,false,true,false,false,true,false,true],[false,false,false,false,false,false,true,false,false,false,true,true,false,true,true],[false,false,false,false,false,false,true,false,false,false,true,true,false,true,false,false,true,true,true,true],[false,false,false,false,false,false,true,false,false,false,true,true,false,true],[false,false,false,false,false,false,true,false,false,false,true,true,false,true,false,false,true,true,true],[false,false,false,false,false,false,true,false,false,false,true,true,true,false,false,true,false,true,false,false,true,false,false,true,false],[false,false,false,false,false,false,true,false,false,false,true,true,true,false,false,true,false,true,false,false,true,false,false,true],[false,false,false,false,false,false,true,false,false,false,true,true,false,true,false,false,false,false,false,false,true],[false,false,false,false,false,false,true,false,false,false,true,true,false,true,false,false,false,false,false,false,true,false,true,false],[false,false,false,false,false,false,true,false,false,false,true,true,false,true,false,false,true,true,false,true,true,true,false],[false,false,false,false,false,false,true,false,false,false,true,true,false,true,false,true,false,false,true,false,false,true,false,true],[false,false,false,false,false,false,true,false,false,false,true,true,false,true,false,true,false,false,true,false,false,true,false,false,true],[false,false,false,false,false,false,true,false,false,false,true,true,false,true,false,true,false,false,true,false,false,true,false,false],[false,false,false,false,false,false,true,false,false,false,true,true,false,true,false,true,false,false,true,false,false,true,false],[false,false,false,false,false,false,true,false,false,false,true,true,false,true,false,false,true,true,false,true,true,false,false,false,false],[false,false,false,false,false,false,true,false,false,false,true,true,false,true,false,false,true,true,false,true,true,false,false,false],[false,false,false,false,false,false,true,false,false,false,true,true,false,true,false,false,true,true,false,true,true,false,false],[false,false,false,false,false,false,true,false,false,false,true,true,false,true,false,false,true,true,false,true,true,false],[false,false,false,false,false,false,true,false,false,false,true,true,false,true,false,false,true,true,false,true,true],[false,false,false,false,false,false,true,false,false,false,true,true,false,true,false,false,true,true,false,true],[false,false,false,false,false,false,true,false,false,false,true,true,true,false,false,true,false,true,false,false,true,false,false,false,true,true,true,false],[false,false,false,false,false,false,true,false,false,false,true,true,true,false,false,true,false,true,false,false,true,false,false,false,true,true,true],[false,false,false,false,false,false,true,false,false,false,true,true,true,false,false,true,false,true,false,false,true,false,false,false,true,true],[false,false,false,false,false,false,true,false,false,false,true,true,true,false,false,true,false,true,false,false,true,false,false,false,true],[false,false,false,false,false,false,true,false,false,false,true,true,true,false,false,true,false,true,false,false,true,false,false,false],[false,false,false,false,false,false,true,false,false,false,true,true,true,false,false,true,false,true,false,false,true,false,false],[false,false,false,false,false,false,true,false,false,false,true,true,true,false,false,true,false,true,false,false,true,false],[false,false,false,false,false,false,true,false,false,false,true,true,false,true,false,false,false,false],[false,false,false,false,false,false,true,false,false,false,true,true,false,false,false,false,true,false,true,false]]
private def route (q : Nat) : List Bool := paths[q]?.getD []
private theorem listed : (List.range (compact.states+1)).all
    (fun q => followWorking compact 0 (route q) == some q) = true := by decide +kernel
theorem all_accessible (q : Nat) (h : q ≤ compact.states) : Accessible compact q := by
  apply reachable_of_path compact 0 q (route q) .initial
  exact eq_of_beq (List.all_eq_true.mp listed q (List.mem_range.mpr (Nat.lt_succ_of_le h)))

def byte (q b : Nat) :=
  (Published.machine.2 / 2^(10*(2*q+b)))%1024

private def agrees (q b : Nat) : Bool :=
  let i := compact.fetch q b
  let w := byte q b
  decide (i.next ≤ compact.states) && (i.next == w/4) &&
   (i.write.toNat == w%2) &&
   (decide (i.move = Move.right) == decide (w/2%2=1))

private theorem byRow : (List.range compact.states).all
    (fun q => agrees q 0 && agrees q 1) = true := by decide +kernel

theorem decode (q b : Nat) (hq : q < compact.states) (hb : b < 2) :
   let i := compact.fetch q b
   let w := byte q b
   i.next ≤ compact.states ∧ i.next = w/4 ∧ i.write.toNat = w%2 ∧
     (i.move = Move.right ↔ w/2%2=1) := by
  have g := List.all_eq_true.mp byRow q (List.mem_range.mpr hq)
  have u : agrees q b = true := by
    rcases (show b = 0 ∨ b = 1 by omega) with rfl|rfl
    · exact (Bool.and_eq_true _ _ |>.mp g).1
    · exact (Bool.and_eq_true _ _ |>.mp g).2
  simp only [agrees,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,decide_eq_decide] at u
  exact ⟨u.1.1.1,u.1.1.2,u.1.2,u.2⟩

def erase (s : Boot.Ray) : Config := ⟨s.q,s.left,s.right⟩

theorem advance (s : Boot.Ray) (hs : s.q ≤ compact.states) :
    erase (Published.step Published.machine s) = step compact (erase s) ∧
    (Published.step Published.machine s).q ≤ compact.states := by
  rcases (show s.q = compact.states ∨ s.q < compact.states by omega) with h|h
  · have c := h.trans states_eq
    have stop : ¬ (erase s).q < compact.states := by
      change ¬ s.q < _
      rw [h]
      exact Nat.lt_irrefl _
    rw [Published.step,ite_eq_left c, step, ite_eq_right stop]
    exact ⟨rfl,hs⟩
  · have z := decode s.q (s.right%2) h (Nat.mod_lt _ (by decide))
    dsimp only at z
    have ne : s.q ≠ Published.machine.1 := by rw [←states_eq]; exact Nat.ne_of_lt h
    rw [Published.step,ite_eq_right ne,step,ite_eq_left (show (erase s).q < compact.states from h)]
    simp only [erase]
    cases e : (compact.fetch s.q (s.right%2)).move with
    | right =>
      have dir := z.2.2.2.mp e
      unfold byte at dir
      simp only [ite_eq_left dir, z.2.1, z.2.2.1, byte]
      exact ⟨True.intro,z.2.1 ▸ z.1⟩
    | left =>
      have dir := mt z.2.2.2.mpr (by rw [e]; decide)
      unfold byte at dir
      simp only [ite_eq_right dir, z.2.1, z.2.2.1, byte]
      exact ⟨True.intro,z.2.1 ▸ z.1⟩

theorem same_run (t : Nat) (s : Boot.Ray) (h : s.q ≤ compact.states) :
    erase (Published.run Published.machine t s) = run compact t (erase s) := by
  induction t generalizing s with
  | zero => rfl
  | succ t ih =>
    rw [Published.run,run,ih _ (advance s h).2,(advance s h).1]

theorem same_halt : Halts compact ⟨0,0,0⟩ ↔ Published.Halts Published.machine := by
  unfold Halts Published.Halts
  apply exists_congr
  intro k
  have h := congrArg Config.q (same_run k ⟨0,0,0,0⟩ (Nat.zero_le _))
  change (Published.run Published.machine k ⟨0,0,0,0⟩).q = (run compact k ⟨0,0,0⟩).q at h
  rw [h,states_eq]

#print axioms all_accessible
#print axioms same_halt
end NFCS.Binary
