import Ops
import Unpair
import Move
import RankOps

namespace Micro.RankBridge
open Loc
open RankField (gain)
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem gateA : ops 1982 = .dn C 1983 1985 := by rfl
private theorem gateB : ops 1983 = .dn C 1984 2 := by rfl
private theorem gateC : ops 1984 = .dn C 2 2051 := by rfl
private theorem credit : ops 2 = .up R 1985 := by rfl

/-- Exactly two successful tests followed by a failure lead to the halt slot. -/
theorem detect (c s w r t : Nat) (e : c = 2) :
    ∃ m : Mem, Steps ops 1982 ⟨0,c,0,s,w,r,0,t⟩ 2051 m := by
  subst c
  exact ⟨⟨0,0,0,s,w,r,0,t⟩,
    .trans (.yes gateA (k:=1) rfl) (.trans (.yes gateB (k:=0) rfl) (.no gateC rfl))⟩

private theorem drain (c s w r t : Nat) :
    Steps ops 1985 ⟨0,c,0,s,w,r,0,t⟩ 1986 ⟨0,0,0,s,w,r,0,t⟩ := by
  have dec : ops 1985 = .dn C 1985 1986 := by rfl
  induction c with
  | zero => exact .no dec rfl
  | succ c ih => exact .trans (.yes dec (k:=c) rfl) ih

private theorem miss (c s w r t : Nat) (e : c ≠ 2) :
    Steps ops 1982 ⟨0,c,0,s,w,r,0,t⟩ 1986 ⟨0,0,0,s,w,r+gain c,0,t⟩ := by
  match c with
  | 0 => exact .trans (.no gateA rfl) (drain 0 s w r t)
  | 1 =>
    exact .trans (.yes gateA (k:=0) rfl)
      (.trans (.no gateB rfl) (.trans (.tick credit) (drain 0 s w (r+1) t)))
  | 2 => exact (e rfl).elim
  | k+3 =>
    exact .trans (.yes gateA (k:=k+2) rfl) (.trans (.yes gateB (k:=k+1) rfl)
      (.trans (.yes gateC (k:=k) rfl) (.trans (.tick credit) (drain k s w (r+1) t))))

/-- A miss preserves the old rank exactly when the cache was zero. -/
theorem observe (c s w r t : Nat) (e : c ≠ 2) :
    Steps ops 1982 ⟨0,c,0,s,w,r,0,t⟩ 0
      ⟨0,(CountUp.unpair s).1,0,(CountUp.unpair s).2,w,r+gain c,0,t⟩ := by
  have split : Unpair ops 1986 S 1994 := by
    exact ⟨rfl,rfl,rfl,⟨rfl,rfl⟩,rfl,⟨rfl,rfl⟩⟩
  have load : Mov ops 1994 L C 0 := by exact ⟨rfl,rfl⟩
  refine .trans (miss c s w r t e) (.trans
    (split.run _ rfl rfl (by decide) (by decide)) ?_)
  simpa only [put,get,add,Nat.zero_add] using load.run (by decide)
    ⟨0,0,(CountUp.unpair s).1,(CountUp.unpair s).2,w,r+gain c,0,t⟩

#print axioms observe
#print axioms detect
end Micro.RankBridge
