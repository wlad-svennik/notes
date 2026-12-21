import Prefix
import MicroShort
import Start133

namespace Micro
open Loc
open CountUp (F E)
open Port133 (Reg State pop arrives initial after first)
open Wall (ShortPath Hit program)
set_option maxRecDepth 18000
set_option maxHeartbeats 4000000

-- Internal slots B,C,L,S,W,R,O,T include a zero placeholder in W.
def cross : Mem := ⟨0,31,0,49,0,9,0,0⟩

theorem seed_match : Wall.first = (@@PC45@@,toRegs cross) := by
  have a : ∀ i, Wall.regs i = toRegs cross i := by decide +kernel
  exact Prod.ext rfl (funext a)

theorem prelude : Steps ops7 @@PC45@@ cross @@PC109@@ (Buf 0 41 initial) :=
  (partial_header 9 31 49 0 0).trans (blocks 31 9 ⟨E 0 31,49,0,0⟩)

private theorem land (v : F) (hp : v.p = 0) (hw : v.w = 0) (hl : 0 < (pop 0 v.l).l) :
    Steps ops7 @@PC109@@ (Buf 0 41 v) 6 (mem ⟨pop 0 v.l,0⟩) := by
  have f := toMODE 41 v
  rw [hp,hw,ite_self] at f
  exact f.trans ((observe133 0 0 v.l 0 0 (by decide)).trans
    (restore7 0 (pop 0 v.l).h (pop 0 v.l).l 0 0 (Nat.ne_of_gt hl)))

def frame (r : Reg) : Wall.State := (6,toRegs (mem ⟨r,0⟩))
def before : Wall.State := frame after

theorem launch : Steps ops7 @@PC45@@ cross 6 (mem ⟨after,0⟩) := by
  have hp : initial.p = 0 := by rw [Port133.initial_eq]
  have hw : initial.w = 0 := by rw [Port133.initial_eq]
  exact prelude.trans (land initial hp hw Port133.alive)

theorem short_prefix : ShortPath Wall.first before := by
  rw [seed_match]
  exact launch.short

theorem fieldS (r : Reg) : (frame r).2 6 = r.l := rfl
theorem stack_live : 0 < before.2 6 := by
  rw [before,fieldS]
  exact Port133.alive
theorem cursor_clear : before.2 7 = 0 := rfl

-- The formal promotion and an ordinary PC8 have a common successor.
def borrow (r : Reg) : State := ⟨{r with l := r.l-1},1⟩
def spent (r : Reg) : Mem := mem ⟨{r with l := r.l-1},0⟩

theorem spend (r : Reg) : Steps ops 6 (mem (borrow r)) 7 (spent r) := by
  have f : ops 6 = .dn W 7 12 := by rfl
  exact .yes f (k:=0) rfl

theorem charged (r : Reg) :
    Wall.upd (toRegs (mem ⟨r,0⟩)) 6 false = toRegs (spent r) := by
  exact (put_upd (mem ⟨r,0⟩) 6 false).symm

theorem post (r : Reg) : ((7 : Nat),Wall.upd (frame r).2 6 false) = (7,toRegs (spent r)) :=
  Prod.ext rfl (charged r)

theorem start_hit :
    Hit program (7,Wall.upd before.2 6 false) ↔ arrives first := by
  rw [before,post,← (spend after).iff_hit]
  exact agrees first


#print axioms prelude
#print axioms launch
#print axioms short_prefix
#print axioms stack_live
#print axioms post
#print axioms start_hit
end Micro
