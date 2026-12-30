import Ops
import Pair

namespace Micro.RankBridge
open Loc
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem ordinaryS : ops 0 = .dn S 1 3 := by rfl

theorem restore (c s w r t : Nat) (e : s ≠ 0) :
    Steps ops 0 ⟨0,c,0,s,w,r,0,t⟩ 16 ⟨0,c,0,s,w,r,0,t⟩ := by
  have inc : ops 1 = .up S 16 := by rfl
  cases s with
  | zero => contradiction
  | succ u => exact .trans (.yes ordinaryS (k:=u) rfl) (.tick inc)

private theorem refill (c w r t : Nat) :
    Steps ops 3 ⟨0,c,0,0,w,r,0,t⟩ 2040 ⟨0,0,0,0,c+w,r,0,t+c+1⟩ := by
  have inc : ops 3 = .up T 4 := by rfl
  have dec : ops 4 = .dn C 5 2040 := by rfl
  have putW : ops 5 = .up W 3 := by rfl
  induction c generalizing w t with
  | zero =>
    rw [Nat.zero_add]
    exact .trans (.tick inc) (.no dec rfl)
  | succ c ih =>
    refine .trans (.tick inc) (.trans (.yes dec (k:=c) rfl) (.trans (.tick putW) ?_))
    rw [show c+1+w = c+(w+1) by omega, show t+(c+1)+1 = t+1+c+1 by omega]
    exact ih (w+1) (t+1)

/-- The rank is retained throughout the reset. The cursor has one field per command. -/
theorem reset (c w r t : Nat) :
    Steps ops 0 ⟨0,c,0,0,w,r,0,t⟩ 16 ⟨0,0,0,CountUp.pair (c+1+t) 0,c+w,r,0,0⟩ := by
  have pair : Pair ops 2040 2046 := by
    exact ⟨rfl,rfl,rfl,⟨rfl,rfl⟩,rfl⟩
  have save : Mov ops 2046 O S 16 := by exact ⟨rfl,rfl⟩
  refine .trans (.no ordinaryS rfl) (.trans (refill c w r t) ?_)
  rw [show t+c+1 = c+1+t by omega]
  refine .trans (pair.run 0 0 0 0 (c+w) r (c+1+t)) ?_
  simpa only [add,put,get,Nat.zero_add] using
    save.run (by decide) ⟨0,0,0,0,c+w,r,CountUp.pair (c+1+t) 0,0⟩

#print axioms reset
#print axioms restore
end Micro.RankBridge
