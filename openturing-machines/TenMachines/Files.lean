module
public import TenMachines.Shortcut
@[expose] public section
namespace TenMachines
open OpenTuring.Machine.Packed

-- Adapted to OpenTuring's row format from R. Gutin, Serialize.lean.
def digit (d : Nat) := Char.ofNat (48 + d)
def digits (n : Nat) : List Char :=
  if n < 10 then [digit n]
  else if n < 100 then [digit (n/10),digit (n%10)]
  else [digit (n/100),digit (n/10%10),digit (n%10)]

def renderRow (m : TM) (i : Nat) : List Char :=
  let code := m.table.lookup i
  digits (i/2) ++ [' ', digit (i%2), ' ', digit (code/2%2), ' ',
    if code%2 = 1 then 'R' else 'L', ' '] ++ digits (code/4) ++ ['\n']

def render (m : TM) : String :=
  String.ofList ((List.range (2*m.workingStates)).flatMap (renderRow m))

/-- A canonical literal with one halt row, writing zero and moving left
from state 44 on zero. The remaining destinations are working states. -/
structure Exact (m : TM) (n : Nat) (text : String) : Prop where
  states : m.workingStates = n
  canonical : m.table.Canonical (2*n)
  haltIndex : 88 < 2*n
  targets : ∀ i : Fin (2*n), if i.val = 88 then m.table.lookup i.val = 4*n
    else m.table.lookup i.val / 4 < n
  bytes : render m = text

end TenMachines
