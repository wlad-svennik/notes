import Ops
import Pair
import Move

namespace Micro
open Loc

private theorem testS133 : ops7 0 = .dn S 1 2 := by rfl

theorem restore7 (b c s w t : Nat) (e : s ≠ 0) :
    Steps ops7 0 ⟨b,c,0,s,w,0,0,t⟩ 6 ⟨b,c,0,s,w,0,0,t⟩ := by
  have inc : ops7 1 = .up O @@PC3@@ := by rfl
  have restore : Mov ops7 @@PC3@@ O S 6 := by exact ⟨rfl,rfl⟩
  cases s with
  | zero => contradiction
  | succ u =>
    refine .trans (.yes testS133 (k:=u) rfl) (.trans (.tick inc) ?_)
    exact restore.run (by decide) ⟨b,c,0,u,w,0,1,t⟩

theorem restore133 (b c s w t : Nat) (e : s ≠ 0) :
    Steps ops 0 ⟨b,c,0,s,w,0,0,t⟩ 6 ⟨b,c,0,s,w,0,0,t⟩ :=
  (restore7 b c s w t e).thaw

private theorem ordinaryS : ops 0 = .dn S 1 2 := by rfl

private theorem clear133 (b c w t : Nat) :
    Steps ops 2 ⟨b,c,0,0,w,0,0,t⟩ 3 ⟨b,c,0,0,w,0,0,0⟩ := by
  have clear : ops 2 = .dn T 2 3 := by rfl
  induction t with
  | zero => exact .no clear rfl
  | succ t ih => exact .trans (.yes clear (k:=t) rfl) ih

-- The extra increment of T happens before a failed test as well.
private theorem refill133 (b c w t : Nat) :
    Steps ops 3 ⟨b,c,0,0,w,0,0,t⟩ @@PC11@@ ⟨b,0,0,0,c+w,0,0,t+c+1⟩ := by
  have inc : ops 3 = .up T 4 := by rfl
  have dec : ops 4 = .dn C 5 @@PC11@@ := by rfl
  have putW : ops 5 = .up W 3 := by rfl
  induction c generalizing w t with
  | zero =>
    rw [Nat.zero_add]
    exact .trans (.tick inc) (.no dec rfl)
  | succ c ih =>
    refine .trans (.tick inc) (.trans (.yes dec (k:=c) rfl) (.trans (.tick putW) ?_))
    rw [show c+1+w = c+(w+1) by omega, show t+(c+1)+1 = t+1+c+1 by omega]
    exact ih (w+1) (t+1)

theorem reset133 (b c w t : Nat) :
    Steps ops 0 ⟨b,c,0,0,w,0,0,t⟩ 6 ⟨b,0,0,CountUp.pair (c+1) 0,c+w,0,0,0⟩ := by
  have pair : Pair ops @@PC11@@ @@PC5@@ := by
    exact ⟨rfl,rfl,rfl,⟨rfl,rfl⟩,rfl⟩
  have save : Mov ops @@PC5@@ O S 6 := by exact ⟨rfl,rfl⟩
  refine .trans (.no ordinaryS rfl) (.trans (clear133 b c w t) (.trans (refill133 b c w 0) ?_))
  rw [Nat.zero_add]
  refine .trans (pair.run b 0 0 0 (c+w) 0 (c+1)) ?_
  simpa only [add,put,get,Nat.zero_add] using
    save.run (by decide) ⟨b,0,0,0,c+w,0,CountUp.pair (c+1) 0,0⟩

#print axioms reset133
#print axioms restore133
end Micro
