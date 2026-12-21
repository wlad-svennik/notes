import Boot
import Lean.Elab.Term

/- Strict parser for a dense binary table. Ordered row 2*q+b describes
the action on symbol b in working state q. Adapted from LiteralTableFiles. -/
namespace Published
open Lean Meta Elab Term
elab "tableCode% " input:term : term => do
  let raw ← whnf (← elabTerm input (some (Lean.mkConst ``String)))
  let .lit (.strVal body) := raw | throwError "expected literal file"
  unless body.endsWith "\n" do throwError "missing final newline"
  let lines := (body.splitOn "\n").dropLast
  let n := lines.length / 2
  unless n > 0 && n < 256 && lines.length == 2*n do throwError "invalid size"
  let mut i := 0
  let mut z := 0
  for line in lines do
    let [q,b,w,d,u] := line.splitOn " " | throwError "expected five columns"
    unless q == toString (i/2) && b == toString (i%2) do throwError "out of order"
    let some k := u.toNat? | throwError "bad target"
    unless k ≤ n && u == toString k && (w == "0" || w == "1") && (d == "L" || d == "R") do
      throwError "invalid action"
    z := z + (4*k + (if d=="R" then 2 else 0) + (if w=="1" then 1 else 0)) * 2^(10*i)
    i := i+1
  return toExpr (n,z)
def machine : Nat × Nat := tableCode% (include_str "machine.tm")
theorem file_matches : machine = (@@STATES@@,Probe.table) := rfl

def step (p : Nat × Nat) (s : Boot.Ray) : Boot.Ray :=
 if s.q = p.1 then s else
 let u := (p.2 / (2^(10*(2*s.q+s.right%2))))%1024
 if u/2%2 = 1 then
   ⟨u/4,s.head+1,2*s.left+u%2,s.right/2⟩
 else
   ⟨u/4,s.head-1,s.left/2,s.left%2+2*(u%2+2*(s.right/2))⟩

def run (p : Nat × Nat) : Nat → Boot.Ray → Boot.Ray
 | 0,s => s
 | n+1,s => run p n (step p s)

def Halts (p : Nat × Nat) := ∃ t : Nat, (run p t ⟨0,0,0,0⟩).q = p.1

theorem trace (n : Nat) (s : Boot.Ray) : run machine n s = Boot.run n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => exact ih (step machine s)
theorem literal : Halts machine ↔ ∃ t : Nat, (Boot.run t ⟨0,0,0,0⟩).q = @@STATES@@ := by
  unfold Halts
  simp only [trace]
  rfl
#print axioms file_matches
#print axioms literal
end Published
