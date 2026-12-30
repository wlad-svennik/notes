import Literal
namespace Boot
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000
structure Ray where
 q : Nat
 head : Int
 left : Nat
 right : Nat
 deriving DecidableEq

-- Low bits come first. The right number starts with the scanned bit.
-- A halt is absorbing, so a run ending in a working state did not halt.
def step (s : Ray) : Ray :=
 if s.q = @@STATES@@ then s else
 let u := (Probe.table / (2^(10*(2*s.q+s.right%2))))%1024
 if u/2%2 = 1 then
   ⟨u/4,s.head+1,2*s.left+u%2,s.right/2⟩
 else
   ⟨u/4,s.head-1,s.left/2,s.left%2+2*(u%2+2*(s.right/2))⟩
def run : Nat → Ray → Ray
 | 0,s => s
 | n+1,s => run n (step s)
theorem add (m n : Nat) (s : Ray) :
    run (m+n) s = run n (run m s) := by
  induction m generalizing s with
  | zero => rw [Nat.zero_add,run]
  | succ m ih =>
                 rw [Nat.succ_add]
                 exact ih (step s)

end Boot
