import Trace
import Image

namespace Wall
open Unary
set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

def regs : Regs := fun j => [0,0,9,0,30,0,49,0][j.val]!
def first : State := (entry,regs)
def blank : Boot.Ray := ⟨0,0,0,0⟩
def shortList (v : Regs) := (fileList v).take 7
def shortDrive (a : Cell) (v : Regs) (pad : Nat) := attached a (stored (shortList v) pad)
def shortPort (d : Node) (v : Regs) (p : Nat) :=
  lt d.sel (stored (shortList v) p) d.word
def start := shortDrive enter regs 443
def ShortPath (a b : State) : Prop :=
  ∃ n, walk program n a = b ∧ ∀ i < n, (walk program i a).1 ≠ program.halt ∧
    (program.node (walk program i a).1).j.val < 7

theorem mask0 : Holds 171 regs := by
  unfold Holds
  decide +kernel

theorem begin0 : check program entry 171 6 enter = true := by decide +kernel

#print axioms mask0
#print axioms begin0
end Wall
