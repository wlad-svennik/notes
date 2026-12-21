import Ops
import Reentry
import Tiles
namespace Micro
open Loc
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem shape133 : Reentry ops7 := by
  unfold Reentry ReentryAt Mov
  decide +kernel

-- Returning through the zero R branch of fetch consumes no cursor field.
-- With B already zero, Load and Star generate I(t,0).
theorem retry133 (c s w t : Nat) :
    Steps ops7 27 ⟨0,c,0,s,w,0,0,t⟩ @@PC76@@ ⟨0,c,0,s,w,0,0,CountUp.I t 0⟩ := by
  have test : ops7 27 = .dn R @@PC55@@ @@PC109@@ := by rfl
  have ld : Load ops7 @@PC109@@ B @@PC94@@ := by decide +kernel
  have st : Star ops7 @@PC94@@ @@PC76@@ := by decide +kernel
  have e := (ld.run 0 c ⟨t,s,0,w⟩ (.inr (.inl rfl))).trans (st.run 0 c _)
  simp only [CountUp.inst,CountUp.F.push,CountUp.unpair_pair,Buf,get] at e
  exact .trans (.no test rfl) e

theorem compare133 (b c s w t : Nat) :
    Steps ops7 @@PC76@@ ⟨b,c,0,s,w,0,0,t⟩ @@PC69@@
      ⟨0,0,0,s,w,0,0,if c=t+1 then b else 0⟩ :=
  reenter shape133 retry133 b c s w t

#print axioms shape133
#print axioms retry133
#print axioms compare133
end Micro
