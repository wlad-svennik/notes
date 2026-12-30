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

private theorem cancelEntry (b c s w t : Nat) :
    Steps ops7 1977 ⟨b,c,0,s,w,0,0,t⟩ 1975 ⟨b,c,0,s,w,0,0,t⟩ := by
  have inc : ops7 1977 = .up T 1974 := rfl
  have dec : ops7 1974 = .dn T 1975 1980 := rfl
  exact .trans (.tick inc) (.yes dec (k:=t) rfl)

-- Returning through the zero R branch of fetch consumes no cursor field.
-- With B already zero, Load and Star generate I(t,0).
theorem retry133 (c s w t : Nat) :
    Steps ops7 27 ⟨0,c,0,s,w,0,0,t⟩ 1975 ⟨0,c,0,s,w,0,0,CountUp.I t 0⟩ := by
  have test : ops7 27 = .dn R 1996 1942 := by rfl
  have ld : Load ops7 1942 B 1957 := by decide +kernel
  have st : Star ops7 1957 1977 := by decide +kernel
  have e := (ld.run 0 c ⟨t,s,0,w⟩ (.inr (.inl rfl))).trans (st.run 0 c _)
  simp only [CountUp.inst,CountUp.F.push,CountUp.unpair_pair,Buf,get] at e
  exact .trans (.no test rfl) (e.trans (cancelEntry _ _ _ _ _))

theorem compare133 (b c s w t : Nat) :
    Steps ops7 1977 ⟨b,c,0,s,w,0,0,t⟩ 1982
      ⟨0,0,0,s,w,0,0,if c=t+1 then b else 0⟩ :=
  (cancelEntry b c s w t).trans (reenter shape133 retry133 b c s w t)

#print axioms shape133
#print axioms retry133
#print axioms compare133
end Micro
