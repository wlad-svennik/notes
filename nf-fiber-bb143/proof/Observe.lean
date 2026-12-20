import Ops
import Unpair
import Move
namespace Micro
open Loc

private theorem gateA : ops7 1982 = .dn C 1983 1985 := by rfl
private theorem gateB : ops7 1983 = .dn C 1984 1985 := by rfl
private theorem gateC : ops7 1984 = .dn C 1985 2051 := by rfl

-- The sole accepting computation is success, success, failure.
theorem detect133 (b c s w t : Nat) (e : c = 2) :
    ∃ m : Mem, Steps ops7 1982 ⟨b,c,0,s,w,0,0,t⟩ 2051 m := by
  subst c
  exact ⟨⟨b,0,0,s,w,0,0,t⟩,
    .trans (.yes gateA (k:=1) rfl) (.trans (.yes gateB (k:=0) rfl) (.no gateC rfl))⟩

private theorem drain133 (b c s w t : Nat) :
    Steps ops7 1985 ⟨b,c,0,s,w,0,0,t⟩ 1986 ⟨b,0,0,s,w,0,0,t⟩ := by
  have drain : ops7 1985 = .dn C 1985 1986 := by rfl
  induction c with
  | zero => exact .no drain rfl
  | succ c ih => exact .trans (.yes drain (k:=c) rfl) ih

private theorem miss133 (b c s w t : Nat) (e : ¬(c = 2)) :
    Steps ops7 1982 ⟨b,c,0,s,w,0,0,t⟩ 1986 ⟨b,0,0,s,w,0,0,t⟩ := by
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
    Steps ops7 1982 ⟨b,c,0,s,w,0,0,t⟩ 0
      ⟨b,(CountUp.unpair s).1,0,(CountUp.unpair s).2,w,0,0,t⟩ := by
  have split : Unpair ops7 1986 S 1994 := by
    exact ⟨rfl,rfl,rfl,⟨rfl,rfl⟩,rfl,⟨rfl,rfl⟩⟩
  have load : Mov ops7 1994 L C 0 := by exact ⟨rfl,rfl⟩
  refine .trans (miss133 b c s w t e) (.trans
    (split.run _ rfl rfl (by decide) (by decide)) ?_)
  simpa only [put,get,add,Nat.zero_add] using load.run (by decide)
    ⟨b,0,(CountUp.unpair s).1,(CountUp.unpair s).2,w,0,0,t⟩

#print axioms observe133
#print axioms detect133
end Micro
