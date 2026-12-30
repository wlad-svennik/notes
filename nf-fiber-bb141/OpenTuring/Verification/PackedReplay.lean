module

public import OpenTuring.Machine.Packed
public meta import OpenTuring.Machine.Packed
public meta import Lean.Elab.Tactic

namespace OpenTuring.Verification

open Lean Meta Elab Tactic OpenTuring.Machine.Packed

private meta def configExpr (c : Configuration) : Expr :=
  mkApp3 (mkConst ``Configuration.mk) (toExpr c.state) (toExpr c.left) (toExpr c.right)

private meta structure Segment where
  start : Configuration
  finish : Configuration
  steps : Nat
  proof : Expr

private meta def join (next : Expr) (left right : Segment) : Segment :=
  ⟨left.start, right.finish, left.steps + right.steps,
    mkAppN (mkConst ``OpenTuring.PartialRun.advance_join [.zero]) #[mkConst ``Configuration, next, configExpr left.start, configExpr left.finish,
      configExpr right.finish, toExpr left.steps, toExpr right.steps, left.proof, right.proof]⟩

/-- A binary counter of adjacent segments. The head is the most recent segment.
Two blocks of equal size become one parent. The last chunk can be short. -/
private meta def pushBlock (next : Expr) (block : Segment) :
    List Segment → List Segment
  | [] => [block]
  | prev :: rest =>
    if prev.steps = block.steps then pushBlock next (join next prev block) rest
    else block :: prev :: rest

/-- Prove a closed packed run from the checkpoint in the goal. Native
evaluation proposes endpoints, and each chunk is checked by kernel reduction.
Append `balanced` to combine adjacent equal-sized chunks first. -/
elab "replay_segment " chunk:num balanced:(" balanced")? : tactic => do
  let bound := chunk.getNat
  if bound == 0 then throwErrorAt chunk "expected a positive chunk bound"
  liftMetaTactic fun goal => goal.withContext do
    let some (_, lhs, rhs) := (← instantiateMVars (← goal.getType)).eq?
      | throwError "expected PartialRun.advance next start steps = some finish"
    unless lhs.isAppOfArity ``OpenTuring.PartialRun.advance 4 && rhs.isAppOfArity ``some 2 do
      throwError "expected PartialRun.advance next start steps = some finish"
    let #[carrier, next, checkpoint, count] := lhs.getAppArgs | unreachable!
    unless ← isDefEq carrier (mkConst ``Configuration) do
      throwError "expected packed configurations"
    let evaluate := mkApp2 (mkConst ``OpenTuring.PartialRun.advance [.zero]) carrier next
    let runChunk ← unsafe evalExpr (Configuration → Nat → Option Configuration)
      (← inferType evaluate) evaluate
    let steps ← unsafe evalExpr Nat (mkConst ``Nat) count
    let start ← unsafe evalExpr Configuration (mkConst ``Configuration) checkpoint
    let mut state := start
    let mut done := 0
    let zero : Segment := ⟨start, start, 0, ← mkEqRefl (← mkAppM ``some #[configExpr start])⟩
    let mut blocks : List Segment := []
    while done < steps do
      let size := min bound (steps - done)
      let some finish := runChunk state size
        | throwError "machine halted before completing the chunk at offset {done}"
      let result ← mkAppM ``some #[configExpr finish]
      let runExpr := mkApp2 evaluate (configExpr state) (toExpr size)
      let edge ← mkAuxTheorem (← mkEq runExpr result) (← mkEqRefl result)
      let segment : Segment := ⟨state, finish, size, edge⟩
      if balanced.isSome then
        blocks := pushBlock next segment blocks
      else
        blocks := [join next (blocks.headD zero) segment]
      state := finish
      done := done + size
    let finish := rhs.appArg!
    unless ← withTransparency .all (isDefEq finish (configExpr state)) do
      throwError "replay endpoint was {repr state}, which does not match the goal"
    let proof := match blocks.reverse with
      | [] => zero
      | first :: rest => rest.foldl (join next) first
    goal.assign proof.proof
    pure []

end OpenTuring.Verification
