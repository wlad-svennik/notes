import Ops
import Unpair
import Move
namespace Micro
open Loc

private theorem gateA : ops7 @@PC69@@ = .dn C @@PC68@@ @@PC66@@ := by rfl
private theorem gateB : ops7 @@PC68@@ = .dn C @@PC67@@ @@PC66@@ := by rfl
private theorem gateC : ops7 @@PC67@@ = .dn C @@PC66@@ @@PC0@@ := by rfl

-- The sole accepting computation is success, success, failure.
theorem detect133 (b c s w t : Nat) (e : c = 2) :
    ∃ m : Mem, Steps ops7 @@PC69@@ ⟨b,c,0,s,w,0,0,t⟩ @@PC0@@ m := by
  subst c
  exact ⟨⟨b,0,0,s,w,0,0,t⟩,
    .trans (.yes gateA (k:=1) rfl) (.trans (.yes gateB (k:=0) rfl) (.no gateC rfl))⟩

private theorem drain133 (b c s w t : Nat) :
    Steps ops7 @@PC66@@ ⟨b,c,0,s,w,0,0,t⟩ @@PC65@@ ⟨b,0,0,s,w,0,0,t⟩ := by
  have drain : ops7 @@PC66@@ = .dn C @@PC66@@ @@PC65@@ := by rfl
  induction c with
  | zero => exact .no drain rfl
  | succ c ih => exact .trans (.yes drain (k:=c) rfl) ih

private theorem miss133 (b c s w t : Nat) (e : ¬(c = 2)) :
    Steps ops7 @@PC69@@ ⟨b,c,0,s,w,0,0,t⟩ @@PC65@@ ⟨b,0,0,s,w,0,0,t⟩ := by
  match c with
  | 0 => exact .trans (.no gateA rfl) (drain133 _ 0 _ _ _)
  | 1 =>
    exact .trans (.yes gateA (k:=0) rfl)
      (.trans (.no gateB rfl) (drain133 _ 0 _ _ _))
  | 2 => exact (e rfl).elim
  | k+3 =>
    exact .trans (.yes gateA (k:=k+2) rfl) (.trans (.yes gateB (k:=k+1) rfl)
      (.trans (.yes gateC (k:=k) rfl) (drain133 _ k _ _ _)))

theorem observe133 (b c s w t : Nat) (e : ¬(c = 2)) :
    Steps ops7 @@PC69@@ ⟨b,c,0,s,w,0,0,t⟩ 0
      ⟨b,(CountUp.unpair s).1,0,(CountUp.unpair s).2,w,0,0,t⟩ := by
  have split : Unpair ops7 @@PC65@@ S @@PC57@@ := by
    exact ⟨rfl,rfl,rfl,⟨rfl,rfl⟩,rfl,⟨rfl,rfl⟩⟩
  have load : Mov ops7 @@PC57@@ L C 0 := by exact ⟨rfl,rfl⟩
  refine .trans (miss133 b c s w t e) (.trans
    (split.run _ rfl rfl (by decide) (by decide)) ?_)
  simpa only [put,get,add,Nat.zero_add] using load.run (by decide)
    ⟨b,0,(CountUp.unpair s).1,(CountUp.unpair s).2,w,0,0,t⟩

#print axioms observe133
#print axioms detect133
end Micro
