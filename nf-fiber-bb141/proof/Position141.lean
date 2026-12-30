import Replay141

namespace CS141
open OpenTuring.Machine.Packed OpenTuring.PartialRun
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Keep the working state in the low byte. The remaining bits encode
    the distance from a left boundary at coordinate -17548. -/
def located (position : Nat) (c : Configuration) : Configuration :=
  { c with state := 256 * position + c.state }

/-- The tape update uses OpenTuring's step. A guard rejects a move
    beyond the left boundary, so subtraction cannot truncate. -/
def locatedStep (s : Configuration) : Option Configuration := do
  let position := s.state / 256
  let c := { s with state := s.state % 256 }
  let c' ← step machine c
  let row := machine.table.lookup (2 * c.state + c.right % 2)
  if row % 2 = 1 then
    return located (position + 1) c'
  else if position = 0 then
    none
  else
    return located (position - 1) c'

theorem position :
    advance locatedStep (located 17548 blank) 17548 =
      some (located (17548 - 10) checkpoint) := by
  replay_segment 128 balanced

/-- The low bits of the left half are closest to the head. Each register
    stores one more unary mark than its value, then a zero separator. -/
def registers : List Nat → Nat
  | [] => 0
  | v :: vs => 2^(v+1) - 1 + 2^(v+2) * registers vs

def padded (pad : Nat) (vs : List Nat) :=
  2^pad - 1 + 2^(pad+2) * registers vs

theorem checkpoint_form :
    checkpoint = ⟨127,
      549755813844 + 2^39 * padded 33 [0,8,3,1,0,0,10,0],
      1699 + 2^11 * 4⟩ := by decide +kernel

#print axioms position
#print axioms checkpoint_form
end CS141
